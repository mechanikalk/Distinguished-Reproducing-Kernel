from pathlib import Path
import datetime, hashlib, json, re, subprocess
root = Path.cwd()
log_path = Path("checks/generated-action-connections-make-check.log")
log = log_path.read_text()
report_rows = re.findall(r"^(checks/[^:]+): examples passed; (\d+) theorem reports checked; axioms: (.*)\.$", log, re.M)
assert len(report_rows) == 71, len(report_rows)
assert sum(int(n) for _,n,_ in report_rows) == 864
assert "Build completed successfully (3133 jobs)." in log
assert "Verified 76 imported files and all three publication checksums." in log
assert "Exact carried-anchor transport checks passed" in log
frozen = json.loads(Path("tmp/generated-action-connections-source-hashes.json").read_text())
changed = [p for p,h in frozen.items() if hashlib.sha256(Path(p).read_bytes()).hexdigest() != h]
assert not changed, changed
subprocess.run(["git","diff","--check","--","v2"], cwd=root.parent, check=True)
modules = ["GeneratedContentConnections", "GeneratedOperatorCoherence", "GeneratedPresentationSelection"]
paths = [Path("Drk/Papers/NoFreeParameters") / (m+".lean") for m in modules]
paths += [Path("checks") / (m+"Checks.lean") for m in modules]
paths += [Path("Drk/Papers/NoFreeParameters.lean"), Path("scripts/check_lean_axioms.py"),
          Path("papers/no-free-parameters/lean.md"), log_path]
record = {
    "verified_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "command": "PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check",
    "exit_code": 0,
    "build_jobs": 3133,
    "check_files": len(report_rows),
    "dependency_reports": sum(int(n) for _,n,_ in report_rows),
    "new_dependency_reports": {path:int(n) for path,n,_ in report_rows if any(m in path for m in modules)},
    "allowed_axioms": ["Classical.choice", "Quot.sound", "propext"],
    "baseline_commit": subprocess.check_output(["git","rev-parse","--short","HEAD"], text=True).strip(),
    "derived_connections": [
        "Existing analytic admission supplies the unique RKHS section representing each actual content component.",
        "The actual successor transports that section by the already generated operator at every recursive iterate.",
        "Any continuous complex-linear operator representing all admitted actual successor content equals that same operator, using admitted kernel-section states and dense-span uniqueness.",
        "Calculated weighted label composition determines full section-operator composition, including all line factors; the projective specialization derives product labels and multipliers from full-carrier multiplication.",
        "C4 and carriage identify one future allowed presentation's calculated scalar kernel readouts with the maintained canonical kernel.",
        "Exact canonical return for the full trace-corrected single-pair commutator gives unitarity, then its quadratic, then dimension two without separate output, quadratic, covariance or determinant premises."
    ],
    "scope": {
        "core_datum_or_c3_changed": False,
        "new_allowed_presentation_inserted_into_datum": False,
        "canonical_rkhs_positivity_constructed": False,
        "content_connections": "Existing shared-return successor and analytic realization, for both signed kernels.",
        "operator_composition": "Existing RKHS; calculated weighted covariance. Projective case retains represented coordinate maps, kernel realization and nonzero chart denominators.",
        "selection": "Candidates of complex dimension n=m+2, using an initial canonical-kernel identification and one legitimate future presentation with the displayed intrinsic-Q kernel readout limit.",
        "constructor_specialization": "The existing specified shared-return action supplies that calculation; this is a compatibility endpoint for its already proved dimension selection.",
        "universal_necessity_proved": False,
        "remaining_calculation": "Obtain the requisite allowed return presentation from intrinsic generation for every full DRK solution."
    },
    "regressions": [
        "Unique represented content with no separately supplied section or representation equality.",
        "Recursive content transport on the actual noncompact ball with its derived coordinate action.",
        "Inverse label transports yield inverse full section operators.",
        "Two prescribed i line factors retain the -1 action on every section.",
        "An actual nonempty constructor branch has an evolving integer successor; scalar readout selection applies at recursive event three."
    ],
    "source_verification": "76 imported files and all three publication checksums",
    "frozen_source_files_checked": len(frozen),
    "frozen_source_changes": changed,
    "exact_checks": [line for line in log.splitlines() if line.startswith("Exact ") and "passed" in line],
    "sha256": {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
}
Path("checks/generated-action-connections-verification.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps({k:record[k] for k in ["exit_code","build_jobs","check_files","dependency_reports","new_dependency_reports","frozen_source_files_checked"]},indent=2))
