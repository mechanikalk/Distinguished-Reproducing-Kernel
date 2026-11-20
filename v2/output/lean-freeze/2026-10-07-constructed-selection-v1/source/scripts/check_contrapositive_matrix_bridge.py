#!/usr/bin/env python3
"""Check the alternative bridge while preserving the original companion byte for byte."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parents[1]
base = root / "output/pdf/kernel-state-tests/IsotropicSelection.lean"
bridge = root / "checks/ContrapositiveMatrixBridge.lean.inc"
target = root / "tmp/contrapositive-selection"
target.mkdir(parents=True, exist_ok=True)
source = target / "MatrixBridge.lean"
dependency_export = '''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let relevant (n : Name) := n.toString.startsWith "Drk." || n.toString.startsWith "ReadOnlyIsotropicSelection."
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    unless relevant name do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun n =>
      if relevant n then some n.toString else none
    let bodyDeps := match info.value? (allowOpaque := true) with
      | some v => deps v
      | none => #[]
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString),
      ("type_references", toJson (deps info.type)),
      ("body_references", toJson bodyDeps)])
  IO.FS.writeFile "tmp/contrapositive-selection/dependencies.json" (Json.pretty (toJson rows))
'''
source.write_text(
    "import Lean\nimport Drk.Papers.NoFreeParameters.ContrapositiveSelection\n"
    + base.read_text() + "\n" + bridge.read_text() + dependency_export
)
command = ["lake", "env", "lean", "-DwarningAsError=true", str(source.relative_to(root))]
result = subprocess.run(command, cwd=root, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
log = target / "matrix-bridge.log"
log.write_text(result.stdout)
reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.S)
axioms = {a.strip() for report in reports for a in report.split(",") if a.strip()}
expected = base.read_text().count("#print axioms") + bridge.read_text().count("#print axioms")
passed = (result.returncode == 0 and len(reports) == expected
          and axioms <= {"propext", "Classical.choice", "Quot.sound"}
          and "sorryAx" not in result.stdout)
record = {
    "command": command, "exit_code": result.returncode, "passed": passed,
    "reports": len(reports), "expected_reports": expected, "axioms": sorted(axioms),
    "sha256": {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in [base, bridge, source, log]},
    "scope": "Two alternative bridge theorems plus the unchanged companion; no edits to the original route."
}
if passed:
    graph = {row["name"]: row for row in json.loads((target / "dependencies.json").read_text())}
    roots = ["Drk.FPL.ContrapositiveSelection.dimension_two_of_transition",
             "Drk.FPL.ContrapositiveMatrixBridge.kernel_defect_of_represented_dimension_ne_two",
             "Drk.FPL.ContrapositiveMatrixBridge.dimension_two_of_represented_transition"]
    closures = {}
    for theorem in roots:
        seen, todo = set(), [theorem]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            row = graph.get(name, {})
            todo.extend(row.get("type_references", []) + row.get("body_references", []))
        closures[theorem] = sorted(seen)
    forbidden = ("Drk.FPL.C7Euler.", "Drk.FPL.Exhaustion.", "Drk.FPL.JointResponse.",
                 "Drk.FPL.KernelBoundaryResponse.", "Drk.FPL.GeometricReturn.",
                 "Drk.DRK.RecursiveResponse.", "Drk.DRK.History.",
                 "ReadOnlyIsotropicSelection.dimension_two_")
    violations = sorted({name for names in closures.values() for name in names
                         if name.startswith(forbidden)})
    record["transitive_local_dependencies"] = closures
    record["forbidden_dependencies"] = violations
    passed = not violations
    record["passed"] = passed
(target / "matrix-bridge-validation.json").write_text(json.dumps(record, indent=2) + "\n")
if not passed:
    raise SystemExit(result.stdout or "Unexpected axiom report count/dependencies.")
print(f"Alternative matrix bridge passed: {len(reports)} reports; {', '.join(sorted(axioms))}.")
