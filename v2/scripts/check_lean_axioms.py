#!/usr/bin/env python3
"""Compile the meaningful examples and reject unexpected proof dependencies."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for path, expected in [("checks/ClosureChecks.lean", 14), ("checks/SelectionChecks.lean", 17),
                       ("checks/ExhaustionChecks.lean", 10),
                       ("checks/DerivationChecks.lean", 23),
                       ("checks/KernelRepresentationChecks.lean", 7),
                       ("checks/KernelRealizationChecks.lean", 18),
                       ("checks/JointResponseChecks.lean", 35),
                       ("checks/WholeStateResponseChecks.lean", 21),
                       ("checks/ReturnBalanceChecks.lean", 9),
                       ("checks/QuadraticReturnChecks.lean", 29),
                       ("checks/MetricReturnChecks.lean", 8),
                       ("checks/RecursiveResponseChecks.lean", 21),
                       ("checks/SectionRecursionChecks.lean", 14),
                       ("checks/ResponseGapChecks.lean", 24),
                       ("checks/ProducedResponseChecks.lean", 6),
                       ("checks/ReturnInvariantChecks.lean", 25),
                       ("checks/ConjunctiveReturnChecks.lean", 18),
                       ("checks/C7EulerChecks.lean", 13),
                       ("checks/KernelBoundaryResponseChecks.lean", 26),
                       ("checks/GeometricReturnChecks.lean", 15),
                       ("checks/KernelGeometryCoverChecks.lean", 19),
                       ("checks/KernelGeometryBridgeChecks.lean", 28),
                       ("checks/KernelGeometryMeasureChecks.lean", 10),
                       ("checks/CH2LieCommutatorsChecks.lean", 30),
                       ("checks/CH2BalancedReturnChecks.lean", 11),
                       ("checks/TraceReturnChecks.lean", 12)]:
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", path],
        cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout)
    free = result.stdout.count("does not depend on any axioms")
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.S)
    dependencies = {x.strip() for report in reports for x in report.split(",") if x.strip()}
    if free + len(reports) != expected or not dependencies <= allowed or "sorryAx" in result.stdout:
        raise SystemExit("Unexpected axiom report:\n" + result.stdout)
    print(f"{path}: examples passed; {expected} theorem reports checked; "
          f"axioms: {', '.join(sorted(dependencies)) or 'none'}.")
