"""Check the note against the cached Lean 4.29.1 modules in concise-ch2-cp2.

Run python3 verify.py from this directory. No dependency is built or written.
"""
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
if os.environ.get("CONCISE_CH2_CP2"):
    PROJECT = Path(os.environ["CONCISE_CH2_CP2"]).expanduser().resolve()
elif len(HERE.parents) > 4:
    PROJECT = HERE.parents[4] / "concise-ch2-cp2"
else:
    PROJECT = HERE.parent / "concise-ch2-cp2"
if not (PROJECT / "verification").is_dir():
    raise SystemExit("Set CONCISE_CH2_CP2 to the concise-ch2-cp2 checkout with compiled checkpoints.")
LEAN = ["elan", "run", "leanprover/lean4:v4.29.1", "lean"]


def checked_paths(directory, module):
    """Verify both the source and the cache of each module in this checkpoint."""
    base = PROJECT / "verification" / directory
    rows = json.loads((base / "checkpoint.json").read_text())["modules"]
    entry = next(row for row in rows if row["module"] == module)
    recorded = Path(entry["source"]).parents[2]
    for row in rows:
        for field in ("source", "artifact", "build_result"):
            path = PROJECT / Path(row[field]).relative_to(recorded)
            if hashlib.sha256(path.read_bytes()).hexdigest() != row[field + "_sha256"]:
                raise SystemExit(f"Checkpoint mismatch in {path}")

    # Receipts mix relative paths and absolute paths from the original checkout.
    # Rebase only project paths. Elan supplies its own standard library.
    receipt = PROJECT / Path(entry["build_result"]).relative_to(recorded)
    search = json.loads(receipt.read_text())["LEAN_PATH"]
    return [str(PROJECT / p.relative_to(recorded)) for item in search.split(os.pathsep)
            if (p := recorded / item).is_relative_to(recorded)]


def check():
    paths = checked_paths("work-native-polar-positivity", "NativePositiveSolution")
    paths += checked_paths("work-native-polar-laws", "NativePolarLawSolution")
    paths += checked_paths("work-native-intrinsic-recovery", "NativeLocalSolution")
    paths += checked_paths("work-native-incidence-steps", "NativeStepSolution")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dict.fromkeys(paths)))
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    result = subprocess.run(LEAN + ["-DwarningAsError=true", "Check.lean"],
                            cwd=HERE, env=env, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        sys.exit(result.stdout or "Lean failed")
    return result.stdout


if __name__ == "__main__":
    current = check()
    recorded = (HERE / "axioms.txt").read_text()
    if current != recorded:
        diff = difflib.unified_diff(recorded.splitlines(True), current.splitlines(True),
                                    fromfile="axioms.txt", tofile="Lean output")
        sys.exit("".join(diff))
    count = sum(line.startswith("'") for line in current.splitlines())
    print(f"PASS  Lean 4.29.1 checked Check.lean and matched {count} axiom reports.")
