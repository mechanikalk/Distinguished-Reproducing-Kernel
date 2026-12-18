"""Replay the finite trace packages with one guarded Lean worker."""
from dataclasses import dataclass
from pathlib import Path
from typing import Callable
import gzip
import hashlib
import json
import os
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "polarization"))
import replay_polarization as prior
from replay_polarization import NS, BASE, require, pivot

sys.path.insert(0, str(ROOT / "residual"))
import replay_residual as previous


@dataclass(frozen=True)
class Audit:
    package: str
    earlier: str
    ledger_hash: str
    proofs: list[Path]
    groups: list[str]
    definitions: set[str]
    check_links: Callable
    preceding: tuple = ()
    readback: Path | None = None
    model_modules: tuple = ()
    sibling_sources: tuple = ()
    pooled_reader: str | None = None

    @property
    def entry(self):
        return self.groups[-2]

    @property
    def model(self):
        return self.groups[-1]


def sources(audit):
    expected = {path for directory in (audit.package, *audit.sibling_sources)
                for path in (ROOT / directory).glob("*.lean")}
    require(len(audit.proofs) == len(expected) and set(audit.proofs) == expected
            and len({path.name for path in expected}) == len(expected),
            "Unlisted or missing Lean file in " + audit.package)
    for earlier in audit.preceding:
        totals = json.loads((ROOT / "verification" / earlier.package / "totals.json").read_bytes())
        require(sources(earlier)[0] == totals["source_sha256"], "Stale " + earlier.package)
    for package, module in [("polarization", prior), ("residual", previous)]:
        totals = json.loads((ROOT / "verification" / package / "totals.json").read_bytes())
        require(module.sources()[0] == totals["source_sha256"], "Stale " + package + " sources")
    hashes, names = {}, {}
    for path in audit.proofs:
        src = path.read_text()
        hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|classical|Classical|propext|sorryAx)\b",
                              src), "Unexpected source in " + path.name)
        require(re.findall("^namespace (.+)$", src, re.M) == [NS[:-1]], "Unexpected namespace")
        decls = re.findall(r"^(theorem|def|abbrev|inductive|structure) (\w+)", src, re.M)
        reports = re.findall(r"^#print axioms (\w+)$", src, re.M)
        require(decls == [("def" if s in audit.definitions else "theorem", s) for s in reports] and reports, "Check " + path.name)
        for short in reports:
            require(NS + short not in names, "Duplicate proof")
            names[NS + short] = path.name
    def hypothesis(src, n):
        return src.split("theorem " + n + " (given : ", 1)[1].split(") :\n", 1)[0]
    require(hypothesis(audit.proofs[-1].read_text(), audit.entry) ==
            hypothesis(prior.SOURCES[-1].read_text(), "polar_select"), "Different input")
    if audit.readback:
        hashes[str(audit.readback.relative_to(ROOT))] = hashlib.sha256(audit.readback.read_bytes()).hexdigest()
    return hashes, names


def with_readback(driver, audit):
    if not audit.readback:
        return driver
    start = "/-- The hypothesis of the recording rule"
    end = '    throwError "Unexpected recording count"\n  return count'
    require(driver.count(start) == driver.count(end) == 1, "Unexpected recording driver")
    reader = audit.readback.read_text()
    if audit.pooled_reader:
        prior_target = NS + "joined_model"
        require(reader.count(prior_target) == 1, "Missing negative readback test")
        reader = reader.replace(prior_target, NS + audit.model)
    return driver.replace(start, reader + "\n" + start).replace(
        end, '    throwError "Unexpected recording count"\n'
             '  let restored ← readRecords input (Environment.ofKernelEnv k)\n'
             '  unless restored == count do throwError "Incomplete readback"\n'
             '  return count')


def replay(audit, names, earlier):
    sys.path.insert(0, str(BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget changed")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    files = prior.HISTORICAL + prior.SOURCES + previous.SOURCES
    for stage in (*audit.preceding, audit):
        files.extend(stage.proofs)
    local = {file.stem for file in files}
    providers = {path.name: path for folder in ("axisread", "normalize", "recovery")
                 for path in (ROOT / folder).glob("*.lean")}
    for path in files:
        for module in re.findall(r"^import (\w+)$", path.read_text(), re.M):
            if module in local:
                continue
            built = base.BUILD / (module + ".lean")
            tag = json.loads(built.with_suffix(".json").read_text())
            require(providers.get(built.name, ROOT / built.name).read_bytes() == built.read_bytes()
                    and base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + module)
    imports = ("RHViewsBoundary RHViewsSelection RHDirectionalSelection RHTraceSelection RHLockSelection "
               "RHMotionComparison RHOverlapSelection RHPencilSelection RHStableReturn RHAffineReturn "
               "RHPolarSelection RHSupportDecide RHResidualReturn").split()
    imports.extend(step.proofs[-1].stem for step in (*audit.preceding, audit))
    driver = pivot.driver(base.BUILD).replace("import RHTracePivot\n", "import RHTracePivot\n" +
                "".join("import " + name + "\n" for name in imports))
    driver = driver.replace(pivot.TARGET, NS + audit.entry).replace("selected_inverse", audit.entry)
    require(audit.entry + "]?" in driver, "Missing corruption test")
    driver = with_readback(driver, audit)
    print("One guarded worker,", base.BUDGET, "MiB maximum", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
        cwd = Path.cwd()
        try:
            os.chdir(tmp)
            for path in files:
                Path(path.name).write_bytes(path.read_bytes())
            Path("TraceAuditCheck.lean").write_text(driver)
            Path("roots").write_text("\n".join([n for n, *_ in earlier] + list(names)))
            Path("groups").write_text("\n".join(s + " " + NS + s for s in audit.groups))
            jobs = [["-o", path.stem + ".olean", path.name] for path in files]
            for args in [*jobs, ["TraceAuditCheck.lean"]]:
                result = base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", ".", *args])
                require(result == 0, "Failed " + args[-1])
            return Path("audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def inspect(audit, raw, hashes, names, old, bind):
    rows, statements, groups, recursors, count = json.loads(raw)
    data = {row[0]: row for row in rows}
    types = {row[0]: row for row in statements}
    require(len(data) == len(rows) and len(types) == count == len(statements), "Invalid count")
    require({n for n, kind, *_ in rows if kind == "theorem"} == types.keys(), "Unrecorded proof")
    require(not names.keys() & {r[0] for r in old}, "A new name shadows a prior declaration")
    require(all(data.get(r[0]) == r for r in old) and all(types.get(r[0]) == r for r in bind),
            "A prior signature or dependency changed")
    for n, kind, _, deps, constants in rows:
        require(kind in {"theorem", "definition", "constructor", "inductive", "recursor"}
                and set(constants) <= set(deps) <= data.keys()
                and not n.startswith(("Mathlib", "Classical.", "Drk", "sorryAx")), "Bad dependency " + n)
    require({n.removeprefix(NS) for n in names if data[n][1] == "definition"} == audit.definitions
            and all(data[n][1] in {"theorem", "definition"} for n in names), "Unexpected definition")
    require([row[0] for row in groups] == audit.groups, "Incomplete subset replay")
    deps = {}
    for key, size, proofs, _ in groups:
        todo, seen = [NS + key], set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(data[n][3])
        require(len(seen) == size and len(seen & types.keys()) == proofs, "Bad subset " + key)
        deps[key] = {n.split(".")[-1] for n in seen}
    for key in audit.groups[:-1]:
        require(not deps[key] & {"DistinctAxis", "trace_line", "trace_closed", "first_trace",
                                 "edge_positive", "image_cover", "cover_iff"}, "Name equality used in " + key)
    audit.check_links(deps)
    model_only = {n.removeprefix(NS) for n, file in names.items() if file in audit.model_modules}
    require(model_only <= deps[audit.model] and not model_only & deps[audit.entry],
            "Expected model-specific lemmas only in the closed example")
    require(set(n.removeprefix(NS) for n in names) <= deps[audit.entry] | model_only | {audit.model},
            "Unused source declaration")
    require(not any(n.startswith("support_") for n in deps[audit.entry]), "Imported support test")
    entry = types[NS + audit.entry][1]
    require(entry == types[NS + "polar_select"][1] and [a[0] for a in entry if a[1]] == ["given"],
            "Changed outer premises")
    require(not types[NS + audit.model][1], "Unexpected model parameter")
    extras = data.keys() - {r[0] for r in old} - names.keys()
    require(all(n.rsplit(".", 1)[0] in names and re.fullmatch(r"match_\d+", n.split(".")[-1])
                and data[n][1] == "definition" for n in extras), "Unexpected new dependency")
    summary = dict(source_sha256=hashes, kernel_sha256=hashlib.sha256(raw).hexdigest(), declarations=len(rows),
                   recorded_statements=count, prior_statements=len(bind), extra_recursors=recursors, groups=groups,
                   contains_distinct_axis={s: "DistinctAxis" in deps[s] for s in audit.groups},
                   outer_proposition_binders={n.removeprefix(NS): [arg[0] for arg in types[n][1] if arg[1]]
                                              for n in names if n in types},
                   no_outer_proposition_binders=sum(not any(b[1] for b in row[1]) for row in statements),
                   new_definitions=sorted(audit.definitions))

    if audit.readback:
        require("hs_member_read" in deps[audit.model] and "hs_member_write" in deps[audit.model],
                "Missing membership rules in the example")
        require(not any("DistinctAxis" in part for part in deps.values()),
                "Expected even the model to avoid DistinctAxis")
        zero = sum(not args for _, args, _ in statements)
        simple = summary["no_outer_proposition_binders"]
        summary["binder_counts"] = dict(no_binders=zero, parameters_only=simple - zero,
                                        with_proposition_binders=count - simple)
        summary["readback_statements"] = count

    def table(local):
        lines = ["declaration\tproposition_binders\tother_binders\ttype"]
        for name in sorted(types):
            if local and name not in names:
                continue
            args = types[name][1]
            lists = [", ".join(a[0] for a in args if a[1] == p) for p in (True, False)]
            label, statement = name, " ".join(data[name][2].split())
            if local:
                label, statement = name.removeprefix(NS), statement.replace(NS, "")
            lines.append("\t".join([label, *lists, statement]))
        return ("\n".join(lines) + "\n").encode()

    return {"totals.json": json.dumps(summary, indent=2, ensure_ascii=False).encode() + b"\n",
            "hypotheses.tsv": table(True), "theorems.tsv.gz": gzip.compress(table(False), mtime=0)}


def run(audit):
    hashes, names = sources(audit)
    OLD = ROOT / "verification" / audit.earlier / "kernel.json.gz"
    OUT = ROOT / ".build" / (audit.package + "-replay")
    saved = OLD.read_bytes()
    require(hashlib.sha256(saved).hexdigest() ==
            audit.ledger_hash, "Different prior ledger")
    old, bind = json.loads(gzip.decompress(saved))[:2]
    if sys.argv[1:] == ["--inventory"]:
        path = ROOT / "verification" / audit.package
        raw = gzip.decompress((path / "kernel.json.gz").read_bytes())
        for file, result in inspect(audit, raw, hashes, names, old, bind).items():
            actual = (path / file).read_bytes()
            if file.endswith(".gz"):
                actual, result = gzip.decompress(actual), gzip.decompress(result)
            require(actual == result, "Stale " + file)
        log = (path / "replay.txt").read_text()
        rows, statements, groups, recursors, count = json.loads(raw)
        require(f"Replayed {len(rows)} declarations in an empty kernel with {recursors} generated recursors" in log
                and f"Recorded and checked {count} entire theorem statements" in log and count == len(statements)
                and all(f"{key}: {size} declarations, {proofs} theorems, {extra} extra recursors" in log
                        for key, size, proofs, extra in groups), "Replay log and ledger disagree")
        require(f"Corrupted {audit.entry} proof rejected" in log and "depends on axioms:" not in log
                and all(log.count("'" + n + "' does not depend on any axioms") == 1 for n in names),
                "Missing axiom or corruption check")
        if audit.readback:
            reader = audit.pooled_reader
            if reader:
                # A later stage may reuse the same reader from the pinned
                # ledger. inspect checks every prior theorem and dependency.
                require((NS + reader in names or NS + reader in {r[0] for r in bind})
                        and NS + reader in {r[0] for r in statements}
                        and "Recorded reader and writer recovered" in log
                        and "Interchanged rule records rejected" in log,
                        "Missing recovery of the recording rules")
            else:
                require("'ModularAudit.recoverRecorded' does not depend on any axioms" in log,
                        "Unverified external reader")
            require(f"Read back {count} entire theorem statements using {reader or audit.model}" in log
                    and "Changed readback type rejected" in log,
                    "Incomplete readback evidence")
        print("Checked the saved kernel inventory and source hashes.")
        return
    require(len(sys.argv) == 1, "Expected --inventory or no arguments")
    raw = replay(audit, names, old)
    require((hashes, names) == sources(audit), "Sources changed during replay")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "kernel.json.gz").write_bytes(gzip.compress(raw, mtime=0))
    for file, result in inspect(audit, raw, hashes, names, old, bind).items():
        (OUT / file).write_bytes(result)
    print("Checked", len(names), "new declarations. Results in", OUT)
