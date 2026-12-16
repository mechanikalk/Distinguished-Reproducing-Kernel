"""Run python3 -B check.py to compile and replay the two projection corollaries."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
base = here.parent / "work-native-whole-return"
sys.path.insert(0, str(base))
from check_entrypoint import ENTRY, LEAN, R, environment, read, require, sha, verify

checkpoint = base / "checkpoint.json"
review = base / "reviews/checkpoint-review.json"
require(sha(checkpoint) == "59302984d8476f8b2513c2802225ba378b613998b1558a989ca0ec3191104061", checkpoint)
require(sha(review) == "29e9728ec3d935f4311d2b2d66a722eba603bceb761f9aeaf0653706c3b6033f", review)
data = read(checkpoint)
verify(data)
entry = next(r for r in data["modules"] if r["module"] == ENTRY.stem)
search = read(entry["build_result"])["LEAN_PATH"]
source = here / "ProjectionArithmetic.lean"
digest = sha(source)
prefix = "Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State."
roots = [prefix + n + ".projection_arithmetic" for n in ("SharedEdge", "Reproduces")]
expected = [prefix + "ProjectionArithmetic", *roots]
require(source.read_text().startswith("import NativeWholeBook\n") and
        source.read_text().count("\nimport ") == 0, "Unexpected import")

with tempfile.TemporaryDirectory(dir=here) as tmp:
    env = environment(tmp + ":" + search)

    def lean(*args, code=None):
        result = subprocess.run([str(LEAN), "-DwarningAsError=true", *args], cwd=R, env=env,
                                text=True, input=code, stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout)
            result.check_returncode()
        return result.stdout.strip()

    artifact = Path(tmp) / "ProjectionArithmetic.olean"
    deps = lean("--deps", str(source)).splitlines()
    require({(R / p).resolve() for p in deps if p.endswith("NativeWholeBook.olean")}
            == {Path(entry["artifact"])}, "Resolved entry point")
    axioms = lean("-R", str(here), "-o", str(artifact), str(source)).splitlines()
    require(axioms == [f"'{n}' does not depend on any axioms" for n in expected], axioms)
    print("\n".join(axioms), flush=True)
    # Use the pinned checker with just the two example roots.
    helper = (base / "KernelReplay.lean").read_text().split("open Elab Command in\nrun_cmd do")[0]
    helper = helper.replace("import NativeWholeBook", "import ProjectionArithmetic")
    out = Path(tmp) / "replay.json"
    names = ", ".join("`" + n for n in roots)
    code = helper + f"""open Elab Command in
run_cmd do
  let env ← getEnv
  let report ← verifyFamily env [{names}]
  IO.FS.writeFile "{out}" report.pretty
"""
    print(lean("--stdin", code=code), flush=True)
    replay = read(out)
    require(set(roots) == set(replay["roots"]), "Proof coverage")
    require(all(replay[k] == 0 for k in ("trust_level", "initial_size", "import_count")), "Replay")
    closure = set(replay["submitted"])
    require(len(closure) == len(replay["submitted"]) and set(expected) <= closure, "Declarations")
    require(not any(n.startswith(("Nat", "Int", "List", "Mathlib.", "Drk.")) for n in closure),
            "Numerical or library dependency")
    require({prefix + n for n in ["returned_spread", "residual_quadrance", "SharedEdge.decode",
            "Reproduces.decode", "shear_decoder", "projection_decoder"]} <= closure, "Readout")
    require(len(closure) + len(replay["generated_recursors"]) == replay["checked_size"], "Size")
    require(digest == sha(source), "Source changed")
    report = dict(source=source.name, source_sha256=digest, checker_sha256=sha(__file__),
                  compiler_sha256=sha(LEAN), checkpoint_sha256=sha(checkpoint),
                  predecessor_review_sha256=sha(review), axiom_reports=axioms,
                  status="passed", replay=replay)
    target = here / "example-audit.json"
    if sys.argv[1:] == ["--record"]:
        with target.open("x") as file:
            json.dump(report, file, ensure_ascii=False, indent=2)
            file.write("\n")
    require(read(target) == report, "Example audit drift")
    print("PASS  Both arithmetic readers give the unit, with no axioms or Nat in the proofs")
