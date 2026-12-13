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
V = W.parent / "work-native-ray-spread"
LEAN = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean")
ENTRY = W / "NativeOrbitReturnEntry.lean"
REVIEW_GROUPS = {
    "origin": {
        "NativeOrbitReturnRow.lean",
        "NativeOrbitReturnScale.lean",
        "NativeOrbitReturnBase.lean",
        "NativeOrbitReturnActions.lean",
        "NativeOrbitReturnFixed.lean",
        "NativeOrbitReturnOrigin.lean",
        "NativeOrbitReturnPropagation.lean",
        "NativeOrbitReturnMotion.lean",
        "NativeOrbitReturnFlag.lean",
        "NativeOrbitReturnSeparation.lean",
        "NativeOrbitReturnBinary.lean",
        "NativeOrbitReturnNeighbors.lean",
        "NativeOrbitReturnCluster.lean",
        "NativeOrbitReturnEliminate.lean",
        "NativeOrbitReturnFlat.lean",
    },
    "recovery": {
        "NativeOrbitReturnPath.lean",
        "NativeOrbitReturnProbe.lean",
        "NativeOrbitReturnLift.lean",
        "NativeOrbitReturnAxis.lean",
        "NativeOrbitReturnFrame.lean",
        "NativeOrbitReturnHalf.lean",
        "NativeOrbitReturnCentre.lean",
        "NativeOrbitReturnRebuild.lean",
        "NativeOrbitReturnInverse.lean",
        "NativeOrbitReturnGeometry.lean",
    },
    "selection": {
        "NativeOrbitReturnDegree.lean",
        "NativeOrbitReturnSelection.lean",
        "NativeOrbitReturnProjection.lean",
        "NativeOrbitReturnSweep.lean",
        "NativeOrbitReturnSample.lean",
        "NativeOrbitReturnBound.lean",
        "NativeOrbitReturnResults.lean",
        "NativeOrbitReturnBook.lean",
    },
    "direct": {
        "NativeOrbitReturnDirect.lean",
        "NativeOrbitReturnEntry.lean",
    },
}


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
    expected = {W / name for group in REVIEW_GROUPS.values() for name in group}
    require(set(W.glob("Native*.lean")) == expected, "Unexpected native source list")
    return sorted(expected)


def check_reviews():
    reviewed = {}
    for group, expected in REVIEW_GROUPS.items():
        path = W / "reviews" / f"{group}-review.json"
        review = read(path)
        require(review["status"].endswith("passed") and not review["unresolved"], path)
        files = review["reviewed_files"]
        require(set(files) == expected and expected.isdisjoint(reviewed), (group, "Review coverage"))
        for name, digest in files.items():
            require(sha(W / name) == digest, name)
        reviewed.update(files)
    require(set(reviewed) == {p.name for p in sources()}, "Incomplete review coverage")
    return reviewed


def environment(search):
    env = dict(os.environ)
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_ABORT_ON_PANIC"] = "1"
    env.update(LEAN_PATH=search, LEAN_SYSROOT=str(LEAN.parents[1]))
    return env


def rebuild(rows):
    # Resolve the new sources from an empty directory. Earlier modules are
    # shared with the recorded builds. Each direct dependency is checked.
    selected = {r["module"]: r for r in rows}
    done = set()
    with tempfile.TemporaryDirectory(prefix="orbit-return-rebuild-", dir=W) as tmp:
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
        collectors = [(W / "OrbitReturnAxioms.lean", "core-owners.json"),
                      (W / "KernelReplay.lean", "kernel-replay.json")]
        for collector, out in collectors:
            old = W / out
            dest = Path(tmp) / out
            code = collector.read_text()
            require(code.count(str(old)) == 1, collector)
            src = Path(tmp) / collector.name
            src.write_text(code.replace(str(old), str(dest)))
            receipt = next(r for p in sorted((W / "builds" / collector.stem).glob("*/result.json"), reverse=True)
                           if (r := read(p))["source_sha256"] == sha(collector) and r["status"] == "passed")
            require(receipt["source_sha256"] == sha(collector) and receipt["status"] == "passed",
                    collector)
            subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", tmp, str(src)],
                           env=local_environment(receipt), cwd=R, check=True)
            require(read(old) == read(dest), out)
            print(f"PASS  Fresh inventory agrees with {out}", flush=True)


def verify(data, fresh=False):
    require(sha(LEAN) == data["compiler_sha256"], LEAN)
    rows = data["modules"]
    require(data["entrypoint"] == str(ENTRY) and
            len(rows) == data["reviewed_mathematical_modules"] == len(sources()), "Review coverage")
    require(set(W.glob("*.lean")) == set(sources()) | {W / "OrbitReturnAxioms.lean", W / "KernelReplay.lean"},
            "Unexpected module in orbit return directory")
    require(set(sources()) == {Path(r["source"]) for r in rows}, "Source list changed")
    check_reviews()
    for group in REVIEW_GROUPS:
        review = W / "reviews" / f"{group}-review.json"
        require(str(review) in data["evidence"], review)
    for row in rows:
        for field in ("source", "artifact", "build_result"):
            require(sha(row[field]) == row[field + "_sha256"], row[field])
    for path, expected in data["evidence"].items():
        require(sha(path) == expected, path)
    owners = read(W / "core-owners.json")
    require(set(owners["owned_modules"]) == {r["module"] for r in rows},
            "Missing native module")
    require(not any(n.startswith(("Mathlib", "Drk")) for n in owners["actual_imports"]), "Unexpected library")
    entry = next(r for r in rows if r["module"] == ENTRY.stem)
    search = read(entry["build_result"])["LEAN_PATH"]
    if fresh:
        rebuild(rows)
    else:
        subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", str(W), str(ENTRY)],
                       cwd=R, env=environment(search), check=True)
    print(f"PASS  {len(rows)} sources, build results and artifacts, "
          f"{len(data['evidence'])} evidence hashes, no Mathlib or Drk in the native audit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true",
                        help="Recompile the new native modules and repeat the inventory and three kernel replays")
    args = parser.parse_args()
    verify(read(W / "checkpoint.json"), args.rebuild)
