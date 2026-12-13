"""Rebuild the compact cubic point tests using the v2 Mathlib environment."""
import difflib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from verify import ALLOWED, CHECKPOINTS, HERE, REPORT, checked_paths, compile_lean


MODULES = ("CubicGenerated", "CubicRay", "CubicPoint", "CubicChart", "CubicSelection",
           "CubicRectangle", "CubicIncidence", "CubicMirror", "CubicSymmetry", "CubicResults")
BASE = "Drk.Papers.NoFreeParameters.CompactCubicCoherentSymbols"


def check():
    paths = [path for entry in CHECKPOINTS for path in checked_paths(*entry)]
    src = Path(*BASE.split(".")).with_suffix(".lean")
    root = (Path(os.environ["FPL_V2"]).expanduser().resolve() if os.environ.get("FPL_V2")
            else next((p for p in HERE.parents if (p / src).is_file()), None))
    if root is None or not (root / src).is_file():
        sys.exit(f"Set FPL_V2 to the v2 checkout containing {src}.")
    if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1":
        sys.exit("Expected the Lean 4.29.1 toolchain.")
    subprocess.run(["lake", "build", BASE], cwd=root, check=True)
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=root, text=True).strip().split(os.pathsep)
    paths.extend(str((root / p).resolve()) for p in lake_path if p)
    reports = []
    with tempfile.TemporaryDirectory(prefix="cubic-test-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(dict.fromkeys([tmp, *paths])))
        env.pop("LEAN_SRC_PATH", None)
        env.pop("LEAN_SYSROOT", None)
        for module in MODULES:
            source = Path(module + ".lean")
            code = (HERE / source).read_text()
            if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
                sys.exit(f"Unexpected declaration or tactic in {source}")
            output = compile_lean(source, HERE, Path(tmp), env)
            entries = REPORT.findall(output)
            if not entries or len(entries) != len(re.findall(r"^#print axioms ", code, re.M)):
                sys.exit(f"Missing axiom reports in {source}\n{output}")
            for entry in entries:
                extra = {item.strip() for item in entry.split(",") if item.strip()} - ALLOWED
                if extra:
                    sys.exit(f"Unexpected axioms in {source}: {sorted(extra)}")
            reports.append(output)
            print(f"Checked {module} ({len(entries)} reports)", flush=True)
    return "".join(reports)


if __name__ == "__main__":
    current = check()
    recorded = (HERE / "cubic-axioms.txt").read_text()
    if current != recorded:
        diff = difflib.unified_diff(recorded.splitlines(True), current.splitlines(True),
                                    fromfile="cubic-axioms.txt", tofile="Lean output")
        sys.exit("".join(diff))
    print(f"PASS  Lean 4.29.1 checked {len(MODULES)} cubic modules. "
          f"Matched {len(REPORT.findall(current))} axiom reports.")
