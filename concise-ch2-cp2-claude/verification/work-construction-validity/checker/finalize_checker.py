"""Freeze only this private checker package after strict evidence and independent review."""
from pathlib import Path
import hashlib
import json

D = Path(__file__).resolve().parent
Q = D.parent
R = D.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
checker = D / "check_concise.py"
inputs = D / "checker-inputs-candidate.json"
review_path = Q / "semantics/checker-review/independent-checker-review.json"
assert sha(review_path) == "3cb0ffb398fd7c59b8894f96623c65b267c511031e06bb1c95821c8aad91d915"
review = read(review_path)
assert review["status"] == "passed" and review["unresolved"] == []
assert review["reviewed_checker_sha256"] == sha(checker)
assert review["reviewed_checker_inputs_sha256"] == sha(inputs)
preflight = read(D / "candidate-preflight.json")
assert preflight["status"] == "passed-private-candidate-preflight-after-final-strict-audit"
assert preflight["checker_sha256"] == sha(checker)
assert preflight["checker_inputs_sha256"] == sha(inputs)
assert preflight["final_strict_private_audit"] is not None
assert preflight["local_graph_sha256"] == sha(Q / "concise-audit/local-references-raw.json")
assert preflight["fresh269_axioms_sha256"] == sha(Q / "concise-audit/owned-axioms.json")
assert preflight["final_strict_private_audit"]["result_sha256"] == sha(Q / "concise-audit/Audit-result.json")
assert len(preflight["negative_tests"]) == 11 and all(row["rejected"] for row in preflight["negative_tests"])
delta = read(D / "bounded-delta.json")
assert delta["status"] == "passed-exact-bounded-checker-delta"
assert delta["candidate_checker_sha256"] == sha(checker)
assert delta["checker_inputs_sha256"] == sha(inputs)
assert delta["original_ast_exact_after_removing_designated_insertions"]
assert len(delta["certificate_required_repairs"]) == 3
assert delta["existing_certificate_forbidden_sets_all_identical"]
assert delta["existing_geometry_required_and_forbidden_sets_all_identical"]
copied_review = D / "independent-checker-review.json"
if copied_review.exists():
    assert copied_review.read_bytes() == review_path.read_bytes()
else:
    copied_review.write_bytes(review_path.read_bytes())
files = ["audit-template.py.txt", "prepare_checker.py", "check_concise.py",
         "checker-inputs-candidate.json", "verify_checker_delta.py", "bounded-delta.json",
         "preflight_checker.py", "candidate-preflight.json", "independent-checker-review.json",
         "finalize_checker.py"]
external = [R / "verification/incidence-validity-baseline/manifest.json",
            R / "verification/incidence-validity-bridge-checkpoint/manifest.json",
            Q / "semantics/concise-preservation/gate-delta-validated.json",
            Q / "semantics/concise-preservation/preservation.json",
            Q / "semantics/concise-preservation/retirement-reference-review.json",
            Q / "concise-audit/Audit.lean", Q / "concise-audit/Audit-result.json",
            Q / "concise-audit/run-inputs.json", Q / "concise-audit/local-references-raw.json",
            Q / "concise-audit/owned-axioms.json", Q / "concise-audit/routes.json"]
manifest = {
    "status": "passed-private-checker-candidate",
    "scope": "Private checker code independently reviewed and preflighted on the final strict private candidate graph and269 fresh builtin/memo AX queries. No main application or complete main audit performed by this package.",
    "main_source_count_after_application": 112,
    "exact_new_owned": 16, "new_routes": {"bridge": 14, "actual_proof": 5, "consumer": 20},
    "old_gate_policy": "Exactly3 old required sets repaired by removing4 obsolete proof suppliers. Every122 old certificate exclusion set and every231 old geometry requirement/exclusion set retained exactly. Two new functions and three inserted blocks are the entire old module AST delta.",
    "data_wrapper_boundary": "Both broad power data wrappers retain old add/neg/sub/mul validity via unchanged Number type/data dependencies; these are explicit diagnostics, not a global supplier-elimination claim.",
    "foundation_boundary": "Existing coefficient-formula solution membership entails geometric Valid through scalar interpretation. The geometric Valid statement is not itself newly encoded as an internal proposition; scalar/module/Nat and the bridge standard3 axioms remain.",
    "files": {name: sha(D / name) for name in files},
    "external_evidence": {str(path.relative_to(R)): sha(path) for path in external},
    "initial_unready_proposal_preserved": {"path": "initial-proposal/manifest.json",
                                          "sha256": sha(D / "initial-proposal/manifest.json")},
}
destination = D / "manifest.json"
if destination.exists():
    assert read(destination) == manifest
else:
    destination.write_text(json.dumps(manifest, indent=2) + "\n")
print("Frozen private checker package:", sha(destination))
