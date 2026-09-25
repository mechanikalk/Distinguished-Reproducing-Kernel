#!/usr/bin/env python3
"""Compile the meaningful examples and reject unexpected proof dependencies."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for path, expected in [("checks/ClosureChecks.lean", 11), ("checks/BoundaryChecks.lean", 13),
                       ("checks/ExhaustionChecks.lean", 7),
                       ("checks/DerivationChecks.lean", 11),
                       ("checks/KernelRepresentationChecks.lean", 7),
                       ("checks/WholeStateResponseChecks.lean", 15),
                       ("checks/ReturnBalanceChecks.lean", 9),
                       ("checks/RecursiveResponseChecks.lean", 14),
                       ("checks/ResponseGapChecks.lean", 22),
                       ("checks/ProducedResponseChecks.lean", 6),
                       ("checks/ReturnInvariantChecks.lean", 16),
                       ("checks/ReturnRealizationChecks.lean", 40),
                       ("checks/FixedPointLawChecks.lean", 25),
                       ("checks/ClosedHistoryChecks.lean", 28),
                       ("checks/KernelBoundaryResponseChecks.lean", 26),
                       ("checks/CH2ModelChecks.lean", 28),
                       ("checks/BallReproductionChecks.lean", 13),
                       ("checks/BalancedTransportChecks.lean", 3)]:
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
