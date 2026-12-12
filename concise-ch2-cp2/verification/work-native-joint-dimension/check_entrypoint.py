"""Verify the previous checkpoint, recompile the addendum and compare a fresh inventory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import subprocess
import sys

X = Path(__file__).resolve().parent
W = X.parent / "work-native-geometric-recovery"
R = X.parents[1]
LEAN = Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean")
NAMES = ["NativeJointDimension", "NativeJointCounterexamples", "NativeJointObservation"]
PROBE = "JointDimensionAxioms"


def check(ok, why):
    if not ok:
        raise ValueError(str(why))


def read(p):
    return json.loads(Path(p).read_text())


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def collect():
    pins = {}

    def pin(p, expected=None):
        p = (R / p).resolve()
        h = digest(p)
        check(expected is None or expected == h, p)
        pins[str(p)] = h

    pin(W / "checkpoint.json", "a886089485887b6ab6578d47ba1db2342fa686b31190191d817b456bd4bfc87e")
    pin(W / "reviews/checkpoint-review.json", "c8197746250750107e03c360c1412801a4794eb9581cea1b4806f6afb5c5f2fe")
    pin(X / "reviews/independent.json", "9886cf4d63bf57999b821c7471a48d5b5078d52e181c7d961bd08a718a3fb8de")
    review = read(X / "reviews/independent.json")
    check(not review["unresolved"] and review["status"].endswith("passed"), "Review")
    for p, h in review["reviewed_files"].items():
        pin(p, h)
    for p in ["README.md", "build_core.py", "check_entrypoint.py", "run_lean.py", "core-owners.json"]:
        pin(X / p)
    check({p.stem for p in X.glob("*.lean")} == set(NAMES + [PROBE]), "Module list")
    attempts = ["0001", "0001", "0002", "0001"]
    for name, number in zip(NAMES + [PROBE], attempts):
        folder = X / "builds" / name / number
        pin(folder / "result.json")
        d = read(folder / "result.json")
        check(d["status"] == "passed" and d["exit_code"] == 0 and d["inputs_unchanged"], name)
        pin(folder / "inputs.json", d["inputs_sha256"])
        args = read(folder / "inputs.json")
        check(args["command"] == d["command"] and "-DwarningAsError=true" in d["command"], name)
        check(args["source_sha256"] == d["source_sha256"], name)
        pin(LEAN, args["compiler_sha256"])
        pin(folder / "output.log", d["output_log_sha256"])
        pin(folder / "deps.stdout")
        pin(folder / "deps.stderr")
        for ext, key in [(".lean", "source_sha256"), (".olean", "artifact_sha256")]:
            pin(X / (name + ext), d[key])
            pin(folder / (name + ext), d[key])
        for p, h in d["dependencies"].items():
            pin(p, h)
    return pins


def main():
    checkpoint = read(X / "checkpoint.json")
    check(collect() == checkpoint["evidence"], "Evidence changed")
    subprocess.run([sys.executable, "-B", str(W / "check_entrypoint.py")], cwd=R, check=True)
    base = read(X / "builds/NativeJointDimension/0001/inputs.json")
    rest = [p for p in base["LEAN_PATH"].split(":") if not (R / p).resolve().is_relative_to(X)]
    with TemporaryDirectory(dir=X) as tmp:
        dest = Path(tmp)
        env = dict(os.environ)
        env.pop("LEAN_SRC_PATH", None)
        env.update(LEAN_PATH=":".join([tmp, *rest]), LEAN_SYSROOT=str(LEAN.parents[1]))
        for name in NAMES + [PROBE]:
            src = X / (name + ".lean")
            if name == PROBE:
                # Redirect only the collector's output so the archived inventory stays intact.
                text = src.read_text()
                old = str(X / "core-owners.json")
                check(text.count(old) == 1, "Output path")
                src = dest / src.name
                src.write_text(text.replace(old, str(dest / "core-owners.json")))
            subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", str(src.parent),
                            "-o", str(dest / (name + ".olean")), str(src)], cwd=R, env=env, check=True)
        fresh = read(dest / "core-owners.json")
        check(fresh == read(X / "core-owners.json"), "Inventory mismatch")
        check(fresh["owned_modules"] == NAMES and fresh["status"] == "passed", "Missing modules")
        check(not any(m.startswith(("Mathlib", "Drk")) for m in fresh["actual_imports"]), "Imports")
    print("PASS  Joint dimension sources, fresh strict rebuild and axiom inventory")


if __name__ == "__main__":
    main()
