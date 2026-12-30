"""Replay the selection appendix against the prepared native Lean project."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3] / "concise-ch2-cp2-rh"
sys.path.insert(0, str(ROOT / "adjoint-return"))
from check_return import prior, lock, run_files, require, NS, JOINT
sys.path.insert(0, str(prior.BASE))
import check as base

SOURCE = HERE / "SelectionRigidity.lean"
ENTRY = NS + "selection_rigidity"
MODEL = ENTRY + "_model"
LOCAL = {"RHStepPower", "RHShearScale", "RHCurvatureWeight"}


def inspect(raw):
    rows, records, groups, _, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(args) == len(records) == count and
            set(args) == {n for n, r in data.items() if r[1] == "theorem"}, "Inventory coverage")
    require(all(r[1] in {"theorem", "definition", "constructor", "inductive", "recursor"}
                for r in rows), "Unexpected declaration or axiom")
    lock.validate(data, args, [ENTRY])
    lock.no_new_foundation(data, [ENTRY])
    general = lock.closure(data, ENTRY)
    require(all(n.split(".")[0] not in {"Nat", "Mathlib", "Classical"} for n in general),
            "External arithmetic or logic")
    require({NS + n for n in ("shear_parameters", "step_power", "ricci_tensor", "determinant_faces",
                              "response_iff", "response_det", "polar_select")} <= general and
            {JOINT + n for n in ("rd_no_four", "rd_three", "rd_terminal_iff", "rax_degree",
                                 "hs_exact_repeat")} <= general, "Missing argument")
    require(not args[MODEL] and NS + "polar_closed" not in general and
            {ENTRY, NS + "polar_recover", NS + "polar_closed"} <= set(data[MODEL][3]),
            "The closed instance must be separate")
    require(groups[0][:2] == ["general", len(general)], "General replay missing")
    print(f"Verified {count} theorem statements. Same inputs and host foundations as polar_select.")


def main():
    lock.sources()
    lock.local_header(SOURCE.read_text(), {"RHPolarSelection", *LOCAL})
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget")
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Audit driver changed")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    for name in LOCAL:
        require((base.BUILD / (name + ".lean")).read_bytes() == (ROOT / (name + ".lean")).read_bytes(),
                "Stale native source " + name)
    driver = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import SelectionRigidity")
    driver = driver.replace(".hs_response_exists]?", ".RH.selection_rigidity]?").replace(
        "Corrupted existence proof", "Corrupted selection proof")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in driver and driver.count(marker) == 1, "Audit hooks changed")
    with TemporaryDirectory(prefix="selection-") as tmp:
        stage = Path(tmp)
        (stage / "ReviewCheck.lean").write_text(driver.replace(marker, marker + lock.kernel_probe([ENTRY])))
        (stage / "roots").write_text(MODEL + "\n" + JOINT + "hs_member_write")
        (stage / "groups").write_text("general " + ENTRY + "\nmodel " + MODEL)
        inputs = prior.inputs()[:-1]
        for p in [*inputs, SOURCE]:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], cwd=stage, check=True)
        cache = ROOT / ".build" / "thermal-stage"
        if all((cache / p.name).is_file() and (cache / (p.stem + ".olean")).is_file()
               and (cache / p.name).read_bytes() == (stage / p.name).read_bytes() for p in inputs):
            for p in inputs:
                shutil.copyfile(cache / (p.stem + ".olean"), stage / (p.stem + ".olean"))
            inputs = []
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            run_files(base, [*inputs, SOURCE, Path("ReviewCheck.lean")])
            inspect((stage / "audit.json").read_bytes())
        finally:
            os.chdir(cwd)


if __name__ == "__main__":
    main()
