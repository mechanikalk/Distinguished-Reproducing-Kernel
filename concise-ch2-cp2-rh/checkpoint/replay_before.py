"""Check the forward implications independently of kernel selection. Run after check_axisread.py."""
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from replay import BASE, HERE, ROOT, RECOVERY, base

SOURCE = HERE / "RHBeforeSelection.lean"
AUDIT = BASE / "tools/Audit.lean"
FORWARD = ["point", "at", "tests"]
EXAMPLE = ["diagonal", "collision", "four"]
NAMES = ["before_selection_" + label for label in FORWARD + EXAMPLE + ["iff"]]
DENY = ["rax_solution", "hs_member", "hs_member_write", "rw_marked", "IntrinsicSum",
        "datum", "sgl_frame", "recovery_tests", "recovery_motion", "checkpoint_same_unit",
        "normalize_criterion", "axisread_select", "axisread_criterion", "opposed_backward",
        "opposed_equivalent", "opposed_all", "opposed_select", "opposed_exists"]


def driver():
    proof = SOURCE.read_text()
    namespace = re.search(r"^namespace (\S+)$", proof, re.M)[1]
    for pattern in [r"^theorem (\w+)", r"^#print axioms (\w+)"]:
        base.need(re.findall(pattern, proof, re.M) == NAMES, "Changed proof inventory")
    base.need(not re.search(r"\b(sorry|admit|axiom|unsafe|opaque|partial|def|abbrev)\b", proof),
              "Unexpected declaration")
    old = (ROOT / "recovery/RHRecoveryTests.lean").read_text()
    opposed = (ROOT / "opposed/RHOpposed.lean").read_text()
    previous = old.split("theorem recovery_tests :", 1)[1].split(") ↔\n    ", 1)[1].split(" := by")[0]
    equation = opposed.split("theorem opposed_inputs (h : (∃ x y, Q x y) ∧\n    ", 1)[1].split(") :\n    ", 1)[0]
    base.need("variable (ret : " + equation + ")\ninclude ret" in proof, "Different return law")
    base.need("theorem before_selection_tests (ee : Q e e) :\n    " + previous + " := by"
              in proof, "Historical tests differ")
    audit = AUDIT.read_text()
    header = audit[audit.index("namespace ModularAudit"):audit.index("open Elab Command in")]
    def names(labels):
        return ", ".join(chr(96) + namespace + ".before_selection_" + n for n in labels)
    return "import Lean.PrettyPrinter\nimport RHBeforeSelection\n" + header + f"""
open Elab Command in
run_cmd do
  let src ← getEnv
  let forward := [{names(FORWARD)}]
  let exampleNames := [{names(EXAMPLE)}]
  let forbiddenNames : List String := {json.dumps(DENY)}
  for (label, roots) in [("Direct derivation",forward), ("Four points",exampleNames)] do
    let inputs ← collect src roots
    for name in inputs.keys do
      if forbiddenNames.contains (name.toString.splitOn ".").getLast! then
        throwError s!"Downstream dependency {{name}}"
    let (_, extra) ← replay inputs
    let proofs := inputs.toList.filter fun (_, c) => kindOf c == "theorem"
    IO.println s!"{{label}} replayed {{inputs.size}} declarations including {{proofs.length}} theorems, plus {{extra}} recursors."
  let both ← collect src (forward ++ exampleNames ++ [{names(["iff"])},
    `{namespace.removesuffix(".RH")}.hs_member_write])
  let (checked, extra) ← replay both
  let count ← record both checked
  IO.println s!"Including the converse and recording, replayed {{both.size}} declarations plus {{extra}} recursors."
  IO.println s!"Kernel checked {{count}} complete theorem recordings."
end ModularAudit
"""


def main():
    base.need(base.digest(base.LEAN) == base.COMPILER, "Unexpected compiler")
    base.need(base.digest(AUDIT) == "e4531030c3aca5c706aa4f67e2a9bdd4a90f4d8f66a864109ed5857c9d68af24",
              "Unexpected replay driver")
    base.need(base.digest(ROOT / "recovery/RHRecoveryTests.lean") == RECOVERY, "December 17 input changed")
    files = [HERE / "RHCheckpoint.lean", ROOT / "opposed/RHOpposed.lean", SOURCE]
    expected = json.loads((ROOT / "verification/opposed/totals.json").read_text())["files"]
    for path in files[:2]:
        base.need(base.digest(path) == expected[str(path.relative_to(ROOT))], "Changed " + path.name)
    for path in [ROOT / "recovery/RHRecoveryTests.lean", ROOT / "axisread/RHAxisReadBoundary.lean",
                 ROOT / "axisread/RHAxisReadMotion.lean", ROOT / "normalize/RHNormalizeFour.lean"]:
        copied = base.BUILD / path.name
        tag = json.loads(copied.with_suffix(".json").read_text())
        base.need(path.read_bytes() == copied.read_bytes() and
                  base.digest(copied.with_suffix(".olean")) == tag[1], "Rebuild " + path.name)
    body = driver()
    print("Source SHA256", base.digest(SOURCE), flush=True)
    print("One guarded Lean worker,", base.BUDGET, "MiB limit", flush=True)
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
        def run(path, *options):
            result = base.guard.main(str(base.LEAN), [*base.FLAGS, "-R", tmp, *options, str(path)])
            base.need(result == 0, "Failed " + path.name)
        for path in files:
            copy = Path(tmp) / path.name
            copy.write_bytes(path.read_bytes())
            run(copy, "-o", str(copy.with_suffix(".olean")))
        audit = Path(tmp) / "BeforeSelectionCheck.lean"
        audit.write_text(body)
        run(audit)


if __name__ == "__main__":
    main()
