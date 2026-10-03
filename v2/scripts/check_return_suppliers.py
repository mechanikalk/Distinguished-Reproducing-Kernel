#!/usr/bin/env python3
"""Compile the additional supplier bridges without modifying either earlier route."""
from pathlib import Path
import ast
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parents[1]
target = root / "tmp/return-suppliers"
target.mkdir(parents=True, exist_ok=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
inputs = [
    "Drk/Papers/NoFreeParameters/ReturnSupplierBridge.lean",
    "Drk/Papers/NoFreeParameters/CH2BalancedReturn.lean",
    "Drk/Papers/NoFreeParameters/TraceReturn.lean",
    "checks/ReturnSupplierChecks.lean",
    "checks/CH2BalancedReturnChecks.lean",
    "checks/ReturnSupplierMatrixBridge.lean.inc",
    "scripts/check_return_suppliers.py",
    "papers/no-free-parameters/return-supplier-audit.md",
]
records = []
start_hashes = {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in inputs}

def check(command, logfile, expected=None):
    result = subprocess.run(command, cwd=root, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (target / logfile).write_text(result.stdout)
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.S)
    axioms = {a.strip() for report in reports for a in report.split(",") if a.strip()}
    passed = result.returncode == 0 and "sorryAx" not in result.stdout
    if expected is not None:
        passed = passed and len(reports) == expected and axioms <= allowed
    records.append({"command": command, "exit_code": result.returncode,
                    "passed": passed, "reports": len(reports),
                    "expected_reports": expected, "axioms": sorted(axioms)})
    if not passed:
        raise SystemExit(result.stdout or "Unexpected axiom count")

check(["lake", "build", "Drk.Papers.NoFreeParameters.ReturnSupplierBridge",
       "Drk.Papers.NoFreeParameters.CH2BalancedReturn"], "build.log")
check(["lake", "env", "lean", "-DwarningAsError=true", "checks/ReturnSupplierChecks.lean"],
      "core.log", 4)

base = root / "output/pdf/kernel-state-tests/IsotropicSelection.lean"
old_bridge = root / "checks/ContrapositiveMatrixBridge.lean.inc"
new_bridge = root / "checks/ReturnSupplierMatrixBridge.lean.inc"
# Reuse the previous compiled dependency exporter as data, without importing
# its Python module (which would run another compilation).
tree = ast.parse((root / "scripts/check_contrapositive_matrix_bridge.py").read_text())
exporter = next(ast.literal_eval(node.value) for node in tree.body
                if isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "dependency_export"
                        for t in node.targets))
exporter = exporter.replace("tmp/contrapositive-selection/dependencies.json",
                            "tmp/return-suppliers/dependencies.json")
source = target / "MatrixSuppliers.lean"
# The Lie imports add scalar-module instances. Select the standard analytic
# real structure explicitly for the unchanged companion's complex derivatives.
# This is a proved mathlib instance, not a mathematical hypothesis.
base_source = base.read_text().replace(
    "noncomputable section\n",
    "noncomputable section\n\n"
    "set_option backward.isDefEq.respectTransparency false\n"
    "local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ\n",
    1,
)
source.write_text("import Lean\nimport Drk.Papers.NoFreeParameters.ReturnSupplierBridge\n"
                  + "import Drk.Papers.NoFreeParameters.CH2BalancedReturn\n"
                  + base_source + "\n" + old_bridge.read_text() + "\n"
                  + new_bridge.read_text() + exporter)
expected = sum(p.read_text().count("#print axioms") for p in [base, old_bridge, new_bridge])
check(["lake", "env", "lean", "-DwarningAsError=true", str(source.relative_to(root))],
      "matrix.log", expected)

graph = {r["name"]: r for r in json.loads((target / "dependencies.json").read_text())}
roots = ["Drk.FPL.ReturnSupplierBridge.returned_gram_of_scalar_conclusions",
         "Drk.FPL.ReturnSupplierBridge.generated_flow_eq",
         "Drk.FPL.ReturnSupplierMatrixBridge.dimension_two_of_existing_scalar_return",
         "Drk.FPL.ReturnSupplierMatrixBridge.dimension_two_of_joint_return",
         "Drk.FPL.ReturnSupplierMatrixBridge.balanced_conditions_from_commutators"]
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
violations = sorted({n for closure in closures.values() for n in closure if n.startswith(forbidden)})
previous = json.loads((root / "output/pdf/contrapositive-selection/verification.json").read_text())
preserved = {path: hashlib.sha256((root / path).read_bytes()).hexdigest() == digest
             for path, digest in previous["source_hashes"].items()}
end_hashes = {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in inputs}
record = {"passed": not violations and all(preserved.values()) and start_hashes == end_hashes,
          "status": "proved-conditional", "sources_stable_during_checks": start_hashes == end_hashes,
          "scope": "Reuse existing scalar conclusions. The CH2 balanced commutator branch supplies its tangent matrix, covariance and determinant-one flow. Connecting an arbitrary DRK realization to the candidate representation remains explicit.",
          "checks": records, "transitive_local_dependencies": closures,
          "forbidden_dependencies": violations, "previous_route_sources_preserved": preserved,
          "sha256": end_hashes}
(root / "output/pdf/contrapositive-selection/supplier-verification.json").write_text(
    json.dumps(record, indent=2) + "\n")
if not record["passed"]:
    raise SystemExit("Dependency/preservation audit failed")
print(f"Return supplier and balanced-branch checks passed: {4 + expected} axiom reports; earlier route sources preserved.")
