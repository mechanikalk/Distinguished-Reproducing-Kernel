"""Incremental Lean examples with an axiom audit on every invocation.

Lake owns compilation caching and transitive dependency invalidation. We audit
its saved compiler messages even when it reuses the compiled check. This is a
trusted local build cache, not an authentication mechanism for hostile caches.
"""
from contextlib import contextmanager
from pathlib import Path, PurePosixPath
import argparse
import fcntl
import hashlib
import json
import os
import re
import signal
import subprocess
import tempfile
import time


TRACE_SCHEMA = "2025-09-10"  # Lean 4.29.1; fail closed on unsupported formats.


class AuditError(RuntimeError):
    pass


def module_name(path):
    p = PurePosixPath(path)
    if (p.suffix != ".lean" or len(p.parts) < 2 or p.parts[0] != "checks"
            or any(not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part)
                   for part in p.with_suffix("").parts)):
        raise AuditError(f"Not a check module path: {path}")
    return ".".join(p.with_suffix("").parts)


def artifact_base(root, path):
    module_name(path)  # Validate before any deletion or target construction.
    return root / ".lake/build/lib/lean" / PurePosixPath(path).with_suffix("")


def invalidate(root, path):
    base = artifact_base(root, path)
    for suffix in (".trace", ".olean", ".olean.hash"):
        base.with_suffix(suffix).unlink(missing_ok=True)


def audit_output(output, expected, allowed):
    if expected < 1:
        raise AuditError("Expected axiom-report count must be positive")
    free = output.count("does not depend on any axioms")
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output, re.S)
    dependencies = {x.strip() for report in reports for x in report.split(",") if x.strip()}
    if free + len(reports) != expected or not dependencies <= allowed or "sorryAx" in output:
        raise AuditError(f"Unexpected axiom report (expected {expected}):\n{output}")
    return sorted(dependencies)


def audit_trace(path, expected, allowed):
    try:
        trace = json.loads(path.read_text())
        if not isinstance(trace, dict) or trace.get("schemaVersion") != TRACE_SCHEMA:
            raise ValueError("unsupported trace schema")
        if trace.get("synthetic") is not False:
            raise ValueError("synthetic trace has no compiler audit")
        if not isinstance(trace.get("depHash"), str) or not trace.get("outputs", {}).get("o"):
            raise ValueError("missing dependency or output record")
        entries = trace["log"]
        if not isinstance(entries, list):
            raise ValueError("missing compiler log")
        messages = []
        for entry in entries:
            if not isinstance(entry, dict) or not isinstance(entry.get("message"), str):
                raise ValueError("malformed compiler message")
            if entry.get("level") not in {"trace", "info"}:
                raise ValueError(f"unexpected compiler message level: {entry.get('level')}")
            if entry["level"] == "info":
                messages.append(entry["message"])
        return audit_output("\n".join(messages), expected, allowed)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        raise AuditError(f"Cannot audit {path}: {exc}") from exc


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        json.dump(value, stream, indent=2)
        stream.write("\n")
    try:
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


@contextmanager
def audit_lock(directory):
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / "lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise AuditError("Another Lean check audit is running in this checkout") from exc
        try:
            yield
        finally:
            fcntl.flock(lock, fcntl.LOCK_UN)


def trace_stamp(path):
    try:
        return (path.stat().st_mtime_ns, hashlib.sha256(path.read_bytes()).hexdigest())
    except FileNotFoundError:
        return None


def build(root, targets, jobs, log_path):
    env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), LAKE_ARTIFACT_CACHE="false")
    # Rehash actual input/artifact bytes instead of trusting .hash sidecars.
    command = ["lake", "--rehash", "--wfail", "build", *targets]
    with log_path.open("w") as log:
        with subprocess.Popen(command, cwd=root, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              start_new_session=True) as process:
            try:
                for line in process.stdout:
                    log.write(line)
                    log.flush()
                    # Keep progress readable; full axiom output stays in the log.
                    if re.search(r"\bBuilt checks\.", line) or "error:" in line:
                        print(line.rstrip(), flush=True)
                returncode = process.wait()
            except BaseException:
                # Stop compiler children as well as Lake before releasing the
                # checkout lock after an interrupted audit.
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                raise
    if returncode:
        tail = "\n".join(log_path.read_text().splitlines()[-40:])
        raise AuditError(f"Lake build failed (exit {returncode}); log: {log_path}\n{tail}")


def run(root, checks, allowed, *, fresh=False, jobs=4):
    root = Path(root).resolve()
    if jobs < 1:
        raise AuditError("Worker count must be positive")
    if not checks or len({path for path, _ in checks}) != len(checks):
        raise AuditError("Select a nonempty list of distinct registered checks")
    targets = ["+" + module_name(path) for path, _ in checks]
    for path, expected in checks:
        if not (root / path).is_file() or expected < 1:
            raise AuditError(f"Missing check or invalid expected count: {path}")
    directory = root / ".lake/check-audit"
    started = time.monotonic()
    with audit_lock(directory):
        report_path = directory / "last-run.json"
        report = {"status": "running", "fresh": fresh, "jobs": jobs,
                  "selected": [path for path, _ in checks], "results": []}
        write_json(report_path, report)
        try:
            if fresh:
                for path, _ in checks:
                    invalidate(root, path)
            before = {path: trace_stamp(artifact_base(root, path).with_suffix(".trace"))
                      for path, _ in checks}
            print(f"Lean checks: {len(checks)} targets; {jobs} Lake worker threads; "
                  f"{'fresh compilation' if fresh else 'incremental build'}.", flush=True)
            build(root, targets, jobs, directory / "lake-build.log")
            for path, expected in checks:
                trace = artifact_base(root, path).with_suffix(".trace")
                try:
                    dependencies = audit_trace(trace, expected, allowed)
                except AuditError:
                    # An invalid report must never remain an accepted cached check.
                    invalidate(root, path)
                    raise
                cached = before[path] is not None and before[path] == trace_stamp(trace)
                status = "cached" if cached else "checked"
                report["results"].append({"path": path, "status": status,
                                          "reports": expected, "axioms": dependencies})
                print(f"{path}: examples passed; {expected} theorem reports checked; "
                      f"axioms: {', '.join(dependencies) or 'none'}; {status}.", flush=True)
            report.update(status="passed",
                          checked=sum(r["status"] == "checked" for r in report["results"]),
                          cached=sum(r["status"] == "cached" for r in report["results"]),
                          reports=sum(expected for _, expected in checks))
        except BaseException as exc:
            report.update(status="failed", error=str(exc))
            raise
        finally:
            report["seconds"] = round(time.monotonic() - started, 3)
            write_json(report_path, report)
        print(f"Lean audit passed: {report['checked']} compiled, {report['cached']} cached; "
              f"{report['reports']} reports revalidated in {report['seconds']:.1f}s.", flush=True)
        return report


def main(root, checks, allowed, argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", help="Registered check paths; default: all")
    parser.add_argument("--fresh", action="store_true", help="Recompile selected checks")
    parser.add_argument("--jobs", type=int, default=None, help="Lake worker threads (default: 4)")
    parser.add_argument("--list", action="store_true", help="List registered checks and exit")
    args = parser.parse_args(argv)
    try:
        jobs = args.jobs if args.jobs is not None else int(os.getenv("DRK_LEAN_CHECK_JOBS", "4"))
        selected = checks
        if args.paths:
            registry = dict(checks)
            names = list(dict.fromkeys(args.paths))
            unknown = [name for name in names if name not in registry]
            if unknown:
                raise AuditError(f"Unregistered checks: {', '.join(unknown)}")
            selected = [(name, registry[name]) for name in names]
        if args.list:
            for path, count in selected:
                print(f"{path}: {count} reports")
            return 0
        run(root, selected, allowed, fresh=args.fresh, jobs=jobs)
    except (AuditError, OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    return 0
