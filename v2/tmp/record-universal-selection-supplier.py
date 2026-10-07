from pathlib import Path
import datetime, hashlib, json, re, subprocess
root = Path.cwd()
logpath = Path("checks/universal-selection-supplier-make-check.log")
log = logpath.read_text()
reports = re.findall(r"^(checks/[^:]+): examples passed; (\d+) theorem reports checked; axioms: (.*)\.$", log, re.M)
assert len(reports) == 71
assert sum(int(n) for _,n,_ in reports) == 868
assert "Build completed successfully (3133 jobs)." in log
assert "Verified 76 imported files and all three publication checksums." in log
assert "Exact carried-anchor transport checks passed" in log
snapshot = json.loads(Path("tmp/universal-selection-supplier-source-hashes.json").read_text())
changed = [p for p,h in snapshot.items() if hashlib.sha256(Path(p).read_bytes()).hexdigest() != h]
assert not changed, changed
subprocess.run(["git", "diff", "--check", "--", "v2"], cwd=root.parent, check=True)
paths = ["Drk/Papers/NoFreeParameters/GeneratedPresentationSelection.lean", "checks/GeneratedPresentationSelectionChecks.lean", "scripts/check_lean_axioms.py", "papers/no-free-parameters/lean.md", str(logpath), "Drk/Papers/NoFreeParameters/JointResponse.lean", "Drk/Papers/DistinguishedReproducingKernel/Analytic.lean", "Drk/Papers/DistinguishedReproducingKernel/Closure.lean"]
record = {
    "verified_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "command":"PYTHONUNBUFFERED=1 DRK_LEAN_CHECK_JOBS=4 make check",
    "exit_code":0,
    "build_jobs":3133,
    "check_files":len(reports),
    "dependency_reports":sum(int(n) for _,n,_ in reports),
    "generated_presentation_selection_reports":8,
    "new_converse_reports":4,
    "allowed_axioms":["Classical.choice","Quot.sound","propext"],
    "baseline_commit":subprocess.check_output(["git","rev-parse","--short","HEAD"],text=True).strip(),
    "new_theorems":["presentation_limit_iff_kernel_return", "presentation_limit_iff_quadratic", "exists_future_presentation_iff_quadratic_pair", "exists_future_presentation_iff_dimension_two"],
    "result":"On an exact admitted branch with a C4 realization and canonical carried kernel, the scalar presentation limit for a proposed intrinsic commutator is equivalent to its kernel invariance and quadratic. Existential event/presentation/pair coverage is equivalent to dimension two for n=m+2.",
    "assumptions":"Existing C4 realization, nontrivial limit filter, admitted branch/state, kernel carriage, and initial canonical-kernel identification. No desired scalar-limit, quadratic, or dimension premise in the converse equivalences.",
    "compiled_signature_audit":"Confirmed no external hcalc premise in the converses and no external event, presentation or pair binders in the existential equivalences; no Hausdorff-State assumption.",
    "scope": {
        "universal_selection_proved":False,
        "constructed_shared_return_selection_preserved":True,
        "quadratic_derived_in_existing_constructor":True,
        "full_datum_counterexample_claimed":False,
        "core_datum_or_c3_changed":False,
        "new_axiom_or_return_form_requirement":False,
        "remaining_obligation":"Calculate actual successor section images from intrinsic generation, or an unavoidable actual future defect. The scalar-only presentation condition does not identify this action; generic c3 has no operational equation supplying it.",
        "existential_pair":"The existing scalar endpoint freely quantifies u,v. The reverse dimension implication does not claim that this constructed pair is extracted from an arbitrary state's carried data."
    },
    "source_audit": [
        "ClosureProposal is explicitly only the structural interface; JointResponse.Requirements.c3 is an uninterpreted predicate.",
        "The frozen FPL statement requires intrinsic generation but does not prescribe a finite Q update.",
        "The DRK source requires presentation equivalence to be established independently of limit agreement.",
        "The geometric section commutator is calculated, but the source distinguishes its curvature response from the actual section projection update."
    ],
    "source_verification":"76 imported files and all three publication checksums",
    "frozen_source_files_checked":len(snapshot),
    "frozen_source_changes":changed,
    "exact_checks":[line for line in log.splitlines() if line.startswith("Exact ") and "passed" in line],
    "sha256":{p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in paths}
}
Path("checks/universal-selection-supplier-verification.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps({k:record[k] for k in ["exit_code","build_jobs","check_files","dependency_reports","new_converse_reports","frozen_source_files_checked"]},indent=2))
