"""Scope the checked result to the current literal-two guard route."""
from pathlib import Path
import hashlib, json

A = Path(__file__).resolve().parent
D = A.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
def write(p, value):
    assert not p.exists(), p
    p.write_text(json.dumps(value, indent=2) + "\n")
r = read(A / "result.json")
assert r["status"] == "passed" and r["exit_code"] == 0
assert r["inputs_sha256"] == sha(A / "inputs.json")
assert r["bound_sources_artifacts_unchanged"] and r["all_actual_import_artifacts_bound"]
assert r["all_import_sidecars_presence_and_hashes_unchanged"]
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
for row in read(A / "import-sidecars.json"):
    p = Path(row["path"])
    assert p.is_file() == row["exists"], p
    if row["exists"]:
        assert sha(p) == row["sha256"], p
B = D / "diagnostic-build-1"
br = read(B / "result.json")
source = D / "NativeJointHalvingGuardDiagnostic.lean"
assert br["exit_code"] == 0 and br["bound_inputs_unchanged"]
assert br["inputs_sha256"] == sha(B / "inputs.json")
assert br["source_sha256"] == sha(source)
assert br["artifact_sha256"] == sha(source.with_suffix(".olean"))
raw = read(A / "full-graph.json")
g = {row["name"]: row for row in raw}
assert len(g) == len(raw)
edges = {n: set(row["dependencies"]) | set(row["type_references"]) | set(row["body_references"])
    for n, row in g.items()}
assert all(row["kind"] != "missing" for row in g.values())
assert all(e <= g.keys() for e in edges.values())
assert all((set(row["type_references"]) | set(row["body_references"])) <= set(row["dependencies"])
    for row in g.values())
owned = {row["name"]: row for row in read(A / "owned-axioms.json")["rows"]}
assert set(owned) == set(read(A / "compiled-inventory.json"))
assert set(owned) == {n for n, row in g.items() if row["module"] == "NativeJointHalvingGuardDiagnostic"}
assert not any(row["kind"] == "axiom" for row in g.values())
assert not any(row["module"].startswith(("Mathlib", "Drk")) for row in g.values())
S = "Concise.NativeJointHalvingGuardDiagnostic."
N = "Concise.NativeGeometryCore."
R = "Concise.NativeJointScalarReflectionCore."
names = {"A", "two", "half", "doubledHalf", "twoTerm", "halfTerm", "witness", "halves",
    "commutes", "sentence", "scalarRule", "nonzeroTwo", "target_well_formed", "witness_well_typed",
    "inverse_two_guard", "empty_context_has_no_guard", "literal_two_nonzero_not_recognized",
    "cross_multiplication_succeeds", "halving_without_guard_rejected", "halving_with_guard_accepted",
    "equality_certificate_without_guard_rejected", "equality_certificate_with_guard_accepted",
    "typed_rule_without_guard_rejected", "typed_rule_with_guard_accepted", "unselected_guard_is_insufficient"}
assert set(owned) == {S + n for n in names}
required = {
    "target_well_formed": ["Concise.NativeJointSyntax.wellFormed", S + "sentence"],
    "witness_well_typed": ["Concise.NativeJointSyntax.infer", S + "witness"],
    "inverse_two_guard": [N + "normalize", S + "half", S + "two"],
    "empty_context_has_no_guard": [N + "member"],
    "literal_two_nonzero_not_recognized": [N + "checkFormula", S + "two"],
    "cross_multiplication_succeeds": [N + "normalize", N + "polyMul", S + "doubledHalf"],
    "halving_without_guard_rejected": [N + "checkEq", S + "doubledHalf"],
    "halving_with_guard_accepted": [N + "checkEq", S + "two", S + "doubledHalf"],
    "equality_certificate_without_guard_rejected": ["Concise.NativeEqualityCore.check", S + "doubledHalf"],
    "equality_certificate_with_guard_accepted": ["Concise.NativeEqualityCore.check", S + "two", S + "doubledHalf"],
    "typed_rule_without_guard_rejected": [R + "inferRule", S + "scalarRule"],
    "typed_rule_with_guard_accepted": [R + "inferRule", S + "nonzeroTwo", S + "scalarRule"],
    "unselected_guard_is_insufficient": [R + "inferRule", S + "nonzeroTwo", S + "scalarRule"],
}
assert {n for n, row in owned.items() if row["kind"] == "theorem"} == {S + n for n in required}
assert not {"Concise.NativeJointOperatorCertificate.accepted",
    "Concise.NativeJointOperatorCertificate.certificate",
    "Concise.NativeJointQuarterTurnCertificate.accepted",
    "Concise.NativeJointQuarterTurnCertificate.add_accepted"} & g.keys()
routes = {}
for name, row in owned.items():
    assert row["equal"] and row["builtin_axioms"] == row["memoized_axioms"] == []
    found, todo = set(), [name]
    while todo:
        n = todo.pop()
        if n not in found:
            found.add(n)
            todo.extend(edges[n])
    req = required.get(name[len(S):], [])
    assert set(req) <= edges[name], (name, req)
    routes[name] = {"kind": row["kind"], "axioms": [], "dependency_count": len(found),
        "required_direct_type_or_body_references": req, "fixed_target_proof_supplier_absent": True}
summary = {"status": "passed", "owned_count": len(owned), "owned_theorems": len(required),
    "full_graph_nodes": len(g), "union_edges": sum(map(len, edges.values())), "selected_routes": len(routes),
    "actual_imported_modules": r["actual_imported_modules"],
    "actual_import_sidecar_present_count": r["actual_import_sidecar_present_count"],
    "actual_import_sidecar_absent_count": r["actual_import_sidecar_absent_count"],
    "all_import_sidecars_presence_and_hashes_unchanged": True,
    "inputs_sha256": sha(A / "inputs.json"), "audit_result_sha256": sha(A / "result.json"),
    "axiom_distribution": {"[]": len(owned)}, "raw_source_model_imports": False,
    "closed_halving_target_well_formed": True, "proposed_witness_well_typed": True,
    "polynomial_cross_multiplication_succeeds": True,
    "empty_guard_route_rejected": True, "explicit_guard_positive_control_accepted": True,
    "closed_halving_acceptance_proved": False, "closed_halving_member_proved": False,
    "literal_two_nonzero_native_proved": False, "universal_nonprovability_claimed": False,
    "new_inference_rule_added": False, "new_scalar_hypothesis_added_to_closed_target": False,
    "scope": "Failure of the tested current rational/ideal/typed-reflection guard route for inverse(1+1)."
        " The target and proposed witness are well typed; the polynomial identity succeeds, but the literal"
        " denominator guard is absent. Guarded checks are diagnostic positive controls only."
        " This is not a proof that no alternative proof exists in the entire calculus.",
    "remaining_native_proposition": "The required literal (1+1) nonzero/nondegeneracy evidence must be"
        " connected explicitly from the datum before any proposed calculus extension.",
    "main_written": False, "original_written": False}
write(A / "routes.json", routes)
write(A / "summary.json", summary)
print(json.dumps(summary, indent=2))
