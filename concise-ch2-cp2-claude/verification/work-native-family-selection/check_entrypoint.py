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
V = W.parent / "work-native-joint-dimension"
LEAN = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean")
LEGACY = {"legacy"}
ENTRY = W / "NativeIncidenceSolution.lean"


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
    return sorted([*W.glob("Native*.lean"), *W.glob("legacy/Native*.lean")])


def environment(search):
    env = dict(os.environ)
    env.pop("LEAN_SRC_PATH", None)
    env.update(LEAN_PATH=search, LEAN_SYSROOT=str(LEAN.parents[1]))
    return env


def rebuild(rows, legacy=False):
    # Resolve the new sources from an empty directory. Earlier modules are
    # shared with the recorded builds. Each direct dependency is checked.
    selected = {r["module"]: r for r in rows if legacy or not r["legacy_comparison"]}
    done = set()
    with tempfile.TemporaryDirectory(prefix="return-replay-", dir=W) as tmp:
        def local_environment(receipt):
            external = [d for d in receipt["LEAN_PATH"].split(":")
                        if not (R / d).resolve().is_relative_to(W)]
            return environment(":".join([tmp, *external]))

        while len(done) < len(selected):
            previous = len(done)
            for name, row in selected.items():
                if name in done:
                    continue
                receipt = read(row["build_result"])
                deps = receipt["dependencies"]
                local = {Path(p).stem for p in deps if (R / p).is_relative_to(W)}
                if not local <= done:
                    continue
                env = local_environment(receipt)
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
            require(len(done) > previous, set(selected) - done)
        print(f"PASS  Fresh strict compilation of {len(done)} modules", flush=True)
        collectors = [(W / "IncidenceAxioms.lean", "incidence-owners.json")]
        if legacy:
            collectors.append((W / "legacy/MeasureFamilyAxioms.lean", "legacy-owners.json"))
        for collector, out in collectors:
            old = W / out
            dest = Path(tmp) / out
            code = collector.read_text()
            require(code.count(str(old)) == 1, collector)
            src = Path(tmp) / collector.name
            src.write_text(code.replace(str(old), str(dest)))
            receipt = read(collector.parent / "builds" / collector.stem / "0001/result.json")
            subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", tmp, str(src)],
                           env=local_environment(receipt), cwd=R, check=True)
            require(read(old) == read(dest), out)
            print(f"PASS  Fresh inventory agrees with {out}", flush=True)


def verify(data, fresh=False, legacy=False):
    require(sha(LEAN) == data["compiler_sha256"], LEAN)
    rows = data["modules"]
    require(set(sources()) == {Path(r["source"]) for r in rows}, "Source list changed")
    for row in rows:
        for field in ("source", "artifact", "build_result"):
            require(sha(row[field]) == row[field + "_sha256"], row[field])
    for path, expected in data["evidence"].items():
        require(sha(path) == expected, path)
    owners = read(W / "incidence-owners.json")
    require(set(owners["owned_modules"]) == {r["module"] for r in rows if not r["legacy_comparison"]},
            "Missing native module")
    require(not any(n.startswith(("Mathlib", "Drk")) for n in owners["actual_imports"]), "Unexpected library")
    entry = next(r for r in rows if r["module"] == ENTRY.stem)
    search = read(entry["build_result"])["LEAN_PATH"]
    if fresh or legacy:
        rebuild(rows, legacy)
    else:
        subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", str(W), str(ENTRY)],
                       cwd=R, env=environment(search), check=True)
    print(f"PASS  {len(rows)} sources, build results and artifacts, "
          f"{len(data['evidence'])} evidence hashes, no Mathlib or Drk in the native audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true",
                        help="Recompile the new native modules and repeat their axiom inventory")
    parser.add_argument("--legacy", action="store_true",
                        help="Include the separate measure comparison in a fresh rebuild")
    args = parser.parse_args()
    verify(read(W / "checkpoint.json"), args.rebuild, args.legacy)
