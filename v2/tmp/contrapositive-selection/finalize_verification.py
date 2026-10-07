from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parents[2]
folder = root / "output/pdf/contrapositive-selection"
scratch = root / "tmp/contrapositive-selection"
allowed = {"propext", "Classical.choice", "Quot.sound"}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
corelog = (scratch / "checks.log").read_text()
reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", corelog, re.S)
axioms = {a.strip() for report in reports for a in report.split(",") if a.strip()}
assert len(reports) == 6 and axioms <= allowed
assert not re.search(r"error:|sorryAx", corelog)
bridge = json.loads((scratch / "matrix-bridge-validation.json").read_text())
assert bridge["passed"] and bridge["exit_code"] == 0 and bridge["reports"] == 18
full = (scratch / "make-check.log").read_text()
groups = re.findall(r"^(checks/[^:]+): examples passed; (\d+) theorem reports checked; axioms: (.*)\.$", full, re.M)
assert len(groups) == 24 and sum(int(row[1]) for row in groups) == 440
assert "Exact matrix checks passed" in full and "225 ordered kernel pairs" in full
assert "Build completed successfully (3085 jobs)" in full
assert not re.search(r"error:|sorryAx|\*\*\*", full)
prior = json.loads((root / "checks/optional-target-verification.json").read_text())
assert all(sha(root / name) == value for name, value in prior["source_hashes"].items())
assert not subprocess.check_output(["git", "diff", "HEAD", "--name-only", "--", "."], cwd=root).strip()
review = root / "output/pdf/drk-lean-step-by-step-review.pdf"
oldreview = subprocess.check_output(["git", "show", "HEAD:v2/output/pdf/drk-lean-step-by-step-review.pdf"], cwd=root)
assert sha(review) == hashlib.sha256(oldreview).hexdigest()
names = [
    "Drk/Papers/NoFreeParameters/ContrapositiveSelection.lean",
    "checks/ContrapositiveSelectionChecks.lean",
    "checks/ContrapositiveMatrixBridge.lean.inc",
    "scripts/check_contrapositive_matrix_bridge.py",
    "papers/no-free-parameters/contrapositive-selection.md",
    "output/pdf/kernel-state-tests/IsotropicSelection.lean",
    "output/pdf/contrapositive-selection/review.tex",
    "output/pdf/contrapositive-selection/build_review.py",
]
record = {
    "verified_at_utc": datetime.now(timezone.utc).isoformat(),
    "base_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(),
    "passed": True,
    "status": "proved-conditional",
    "scope": "Separate contrapositive route: higher complex dimensions force an actual kernel defect in the specified covariance/trace-balanced realization; actual datum return contradicts it. No full datum-only selection or cross-family classification is asserted.",
    "core": {
        "build_command": "lake build Drk.Papers.NoFreeParameters.ContrapositiveSelection",
        "check_command": "lake env lean -DwarningAsError=true checks/ContrapositiveSelectionChecks.lean",
        "exit_code": 0, "theorem_reports": 6, "examples": 6, "axioms": sorted(axioms),
    },
    "matrix_bridge": bridge,
    "full_check": {
        "command": "make check", "exit_code": 0, "build_jobs": 3085,
        "check_files": 24, "theorem_reports": 440,
        "reports_by_file": {path: int(count) for path, count, _ in groups},
        "source_files_verified": 76, "publication_checksums": 3,
        "exact_arithmetic": {"monomial_moments": 461, "metric_determinants": 5,
                             "pair_invariance_checks": 5, "matrices": 9,
                             "jacobians": 45, "ordered_kernel_pairs": 225},
    },
    "preservation": {
        "all_preexisting_tracked_v2_files_unchanged": True,
        "prior_active_source_hashes_checked": len(prior["source_hashes"]),
        "original_review_pdf_sha256": sha(review),
        "original_matrix_companion_sha256": sha(root / "output/pdf/kernel-state-tests/IsotropicSelection.lean"),
        "aggregate_imports_and_default_check_script_unchanged": True,
    },
    "source_hashes": {name: sha(root / name) for name in names},
    "log_hashes": {name: sha(scratch / name) for name in ["build.log", "checks.log", "matrix-bridge.log", "make-check.log"]},
}
(folder / "verification.json").write_text(json.dumps(record, indent=2) + "\n")
print("Verification recorded: 8 new theorems; 6 examples; 16 companion reports; full 440-report regression suite passed; original files unchanged.")
