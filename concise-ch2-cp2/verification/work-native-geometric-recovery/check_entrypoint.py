"""Validate the local snapshot. Optionally rebuild every new native source in isolation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

W = Path(__file__).resolve().parent
R = W.parents[1]
V = W.parent / "work-native-complete-foundations"
LEAN = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean")
LEGACY = {"selection-bridge", "chart-comparison"}
ENTRY = W / "NativeGeometricRecovery.lean"


def read(path):
    return json.loads(Path(path).read_text())


def require(ok, why):
    if not ok:
        raise ValueError(str(why))


def sha(p):
    with Path(p).open("rb") as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
        return h.hexdigest()


def sources():
    return sorted([ENTRY, *W.glob("*/Native*.lean")])


def environment(search):
    env = dict(os.environ)
    env.pop("LEAN_SRC_PATH", None)
    env.update(LEAN_PATH=search, LEAN_SYSROOT=str(LEAN.parents[1]))
    return env


def rebuild(rows, search):
    # Exclude every previous W artifact from the search path. Imported modules
    # outside W are inherited from the verified completed-foundations checkpoint.
    external = [d for d in search.split(":") if not (R / d).resolve().is_relative_to(W)]
    native = {r["module"]: r for r in rows if not r["legacy_comparison"]}
    done = set()
    with tempfile.TemporaryDirectory(prefix="geometric-replay-", dir=W) as tmp:
        env = environment(":".join([tmp, *external]))
        while len(done) < len(native):
            previous = len(done)
            for name, row in native.items():
                if name in done:
                    continue
                deps = read(row["build_result"])["dependencies"]
                local = {Path(p).stem for p in deps if Path(p).is_relative_to(W)}
                if not local <= done:
                    continue
                src = Path(row["source"])
                result = subprocess.run([str(LEAN), "--deps", str(src)], env=env, cwd=R,
                                        check=True, capture_output=True, text=True)
                resolved = {(R / p).resolve() for p in result.stdout.splitlines() if p}
                expected = {((Path(tmp) / Path(p).name) if (R / p).is_relative_to(W)
                             else (R / p)).resolve() for p in deps}
                require(resolved == expected, (name, resolved ^ expected))
                cmd = [str(LEAN), "-DwarningAsError=true", "-R", str(src.parent),
                       "-o", str(Path(tmp) / (name + ".olean")), str(src)]
                subprocess.run(cmd, cwd=R, env=env, check=True)
                done.add(name)
            require(len(done) > previous, set(native) - done)
    print(f"PASS  Fresh strict compilation of {len(done)} native modules including the entrypoint")


def verify(data, fresh=False):
    require(sha(LEAN) == data["compiler_sha256"], LEAN)
    rows = data["modules"]
    require(set(sources()) == {Path(r["source"]) for r in rows}, "Source list changed")
    for row in rows:
        for field in ("source", "artifact", "build_result"):
            require(sha(row[field]) == row[field + "_sha256"], row[field])
    for path, expected in data["evidence"].items():
        require(sha(path) == expected, path)
    imports = read(W / "core-owners.json")["actual_imports"]
    require(not any(n.startswith(("Mathlib", "Drk")) for n in imports), "Unexpected library")
    entry = next(r for r in rows if r["module"] == ENTRY.stem)
    search = read(entry["build_result"])["LEAN_PATH"]
    if fresh:
        rebuild(rows, search)
    else:
        subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", str(W), str(ENTRY)],
                       cwd=R, env=environment(search), check=True)
    print(f"PASS  {len(rows)} sources, build results and artifacts, "
          f"{len(data['evidence'])} evidence hashes, no Mathlib or Drk in the native audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true",
                        help="Recompile the new native modules with external prerequisites cached")
    verify(read(W / "checkpoint.json"), parser.parse_args().rebuild)
