"""Replay the comparison after the serial audit/check_axisread.py build."""
import hashlib
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT / ".build/base"
if not (BASE / "check.py").is_file():
    raise SystemExit("Build the separate copy with python3 -B audit/check_axisread.py first.")
sys.path.insert(0, str(BASE))
import check as base

RECOVERY = "5fb65818b39f5dc1d139cccb5b7a1684d80d12dd7430c9c42e47ac70cccbef21"
NAMES = ["checkpoint_step", "checkpoint_turn", "checkpoint_same_unit", "checkpoint_point_limit"]


def main():
    base.need(base.digest(base.LEAN) == base.COMPILER, "Unknown Lean compiler")
    old = ROOT / "recovery/RHRecoveryTests.lean"
    base.need(base.digest(old) == RECOVERY, "December 17 source changed")
    for file in [old, ROOT / "axisread/RHAxisReadMotion.lean", ROOT / "normalize/RHNormalizeFour.lean",
                 ROOT / "normalize/RHNormalizeCriterion.lean"]:
        base.need(file.read_bytes() == (base.BUILD / file.name).read_bytes(), "Rebuild " + file.name)
    proof = (HERE / "RHCheckpoint.lean").read_text()
    namespace = re.search(r"^namespace (\S+)$", proof, re.M)[1]
    base.need(re.findall(r"^theorem (\w+)", proof, re.M) == NAMES, "Unexpected theorems")
    base.need(re.findall(r"^#print axioms (\w+)", proof, re.M) == NAMES, "Missing axiom reports")
    audit = (BASE / "tools/Audit.lean").read_text()
    start = audit.index("namespace ModularAudit")
    last = "  return (checked, generated.length)"
    driver = "import Lean.PrettyPrinter\n" + proof + "\n" + audit[start:audit.index(last) + len(last)]
    roots = ", ".join(chr(96) + namespace + "." + n for n in NAMES)
    driver += """
open Elab Command in
run_cmd do
  let src ← getEnv
  let inputs ← collect src [""" + roots + """]
  let (_, recursors) ← replay inputs
  IO.println s!"Empty kernel replayed {inputs.size} declarations with {recursors} generated recursors."
end ModularAudit
"""
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    os.environ["LEAN_PATH"] = str(base.BUILD)
    print("Source SHA256", hashlib.sha256(proof.encode()).hexdigest(), flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        source = Path(tmp) / "Compare.lean"
        source.write_text(driver)
        return base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", tmp, str(source)])


if __name__ == "__main__":
    sys.exit(main())
