"""Exact owner and source-context gates for the existing-datum member-to-scalar bridge."""
from pathlib import Path
from collections import Counter
import hashlib, json

A = Path(__file__).resolve().parent
D = A.parent
J = D.parent
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def write(p, value):
    assert not p.exists(), p
    p.write_text(json.dumps(value, indent=2) + "\n")
r = read(A / "result.json")
assert r["status"] == "passed" and r["exit_code"] == 0
assert r["bound_sources_artifacts_unchanged"] and r["all_actual_import_artifacts_bound"]
assert r["all_import_sidecars_presence_and_hashes_unchanged"]
assert r["inputs_sha256"] == sha(A / "inputs.json")
inputs = read(A / "inputs.json")
for p, h in inputs["files"].items():
    assert sha(Path(p)) == h, p
for row in read(A / "import-sidecars.json"):
    p = Path(row["path"])
    assert p.is_file() == row["exists"], p
    if row["exists"]:
        assert sha(p) == row["sha256"] == inputs["files"][str(p)], p
for module, build in [("NativeJointMemberScalarConclusions", "conclusions-build-1"),
                      ("NativeJointMemberScalarBridge", "bridge-build-1")]:
    B = D / build
    result = read(B / "result.json")
    assert result["exit_code"] == 0 and result["bound_inputs_unchanged"]
    assert result["all_bound_sidecars_presence_hashes_unchanged"]
    assert result["inputs_sha256"] == sha(B / "inputs.json")
    assert result["source_sha256"] == sha(D / (module + ".lean"))
    assert result["artifact_sha256"] == sha(D / (module + ".olean"))
    for p, h in read(B / "inputs.json")["files"].items():
        assert sha(Path(p)) == h, p
checkpoint = J / "membership-checkpoint"
for name, h in read(checkpoint / "manifest.json")["files"].items():
    assert sha(checkpoint / name) == h, name

raw = read(A / "full-graph.json")
g = {row["name"]: row for row in raw}
assert len(g) == len(raw)
edges = {name: set(row["dependencies"]) | set(row["type_references"]) | set(row["body_references"])
         for name, row in g.items()}
assert all(row["kind"] != "missing" for row in g.values())
assert all(deps <= g.keys() for deps in edges.values())
assert all(set(row["type_references"]) | set(row["body_references"]) <= set(row["dependencies"])
           for row in g.values())
owned = {row["name"]: row for row in read(A / "owned-axioms.json")["rows"]}
assert set(owned) == set(read(A / "compiled-inventory.json"))
assert set(owned) == {n for n, row in g.items()
    if row["module"] in {"NativeJointMemberScalarConclusions", "NativeJointMemberScalarBridge"}}
H = {row["name"] for row in read(A / "imported-drk-theorem-inventory.json")}
contexts = {name: set(rows) for name, rows in read(J / "membership-audit/context-sets.json").items()}
cache = {}
def closure(name):
    if name not in cache:
        found, pending = set(), [name]
        while pending:
            n = pending.pop()
            if n not in found:
                found.add(n)
                pending.extend(edges[n])
        cache[name] = found
    return cache[name]

C = "Concise.NativeJointMemberScalarConclusions."
B = "Concise.NativeJointMemberScalarBridge."
Q = "Concise.NativeJointOperatorScalarsQuotient."
R = "Concise.NativeJointOperatorReflectionQuotient."
F = "Concise.NativeJointReflectionMeaning."
M = "Concise.NativeJointReflectionMembership."
K = "Concise.NativeJointReflectionCode."
S = "Concise.NativeJointOperatorScalarsMeaning."
T = "Concise.NativeJointOperatorCubic."
spec = {
    C + "Conclusions": ("none", [Q + "Scalar", Q + "imag", R + "star", T + "power",
                                    "Concise.PolynomialSemanticsCore.evaluateTable", "Concise.CompactCubicCore.table"]),
    C + "derive": ("none", [Q + "zero_ne_one", Q + "imag_square", R + "star_imag", T + "compact_cubic"]),
    B + "operators_of_full": ("none", ["Exists.casesOn", "Exists.intro", "Nonempty.intro",
        "Concise.NativeJointOperatorScalarsCore.QuarterTurn.mk",
        "Concise.NativeJointOperatorReflectionCore.Reflection.mk"]),
    B + "ScalarResult": ("none", ["Exists", S + "pointGroup", C + "Conclusions"]),
    B + "scalars_of_full": ("none", [B + "operators_of_full", "Exists.casesOn", "Nonempty.casesOn",
        "Exists.intro", C + "derive", S + "point_nonzero"]),
    B + "full_of_member": ("state_and_scalar_readout", [F + "sentence_meaning", "Concise.NativeJointMembership.member_native"]),
    B + "operators_of_member": ("state_and_scalar_readout", [B + "operators_of_full", B + "full_of_member"]),
    B + "scalars_of_member": ("state_and_scalar_readout", [B + "scalars_of_full", B + "full_of_member"]),
    B + "solution_scalars": ("admission_reproduction", [B + "scalars_of_member", M + "solution_member"]),
}
assert set(owned) == set(spec)
axes = {n for n, row in g.items() if row["kind"] == "axiom"}
assert axes == {"propext", "Quot.sound", "Classical.choice"}
forbidden = {
    F + "exists_reflection", F + "exists_of_accepted",
    M + "solution_full_native", M + "solution_native",
    "Concise.NativeJointReflectionCertificate.accepted",
    S + "canonicalQuarterTurn", S + "actualQuarterTurn", S + "OperatorScalar",
    S + "actual_quotient_imaginary_unit", S + "actual_quotient_nontrivial",
    "Concise.NativeJointQuarterTurnMeaning.square", "Concise.NativeJointQuarterTurnMeaning.additive",
    "Concise.NativeJointOperatorCertificate.accepted",
}
assert not forbidden & g.keys()
assert not any(n.startswith("Concise.NativeJointOperatorReflectionMeaning.") or
               n.startswith("Concise.NativeJointSpecificationMeaning.") or
               n.startswith("Concise.NativeJointSpecificationCertificate.") for n in g)
routes = {}
for name, (group, direct) in spec.items():
    c = closure(name)
    actual_axes = axes & c
    row = owned[name]
    assert row["equal"] and set(row["builtin_axioms"]) == set(row["memoized_axioms"]) == actual_axes
    assert H & c == contexts[group], (name, sorted((H & c) - contexts[group]), sorted(contexts[group] - (H & c)))
    assert set(direct) <= set(g[name]["body_references"]), (name, direct)
    assert not any(n.startswith("Classical.") for n in g[name]["body_references"])
    if name.startswith(C):
        expected_axes = {"Quot.sound"} if name == C + "Conclusions" else {"Quot.sound", "propext"}
        assert actual_axes == expected_axes
        assert not any(g[n]["module"].startswith(("Mathlib", "Drk")) for n in c)
        assert not any(n.startswith(S) or n.startswith(F) or n.startswith(M) or n.startswith(K) for n in c)
    else:
        assert actual_axes == axes
        if name in {B + "operators_of_full", B + "ScalarResult", B + "scalars_of_full"}:
            assert not any(n.startswith(M) or n.startswith(K) or
                n.startswith("Concise.NativeJointReflectionCertificate.") for n in c)
        if name in {B + "full_of_member", B + "operators_of_member", B + "scalars_of_member"}:
            assert not {K + "accepted", K + "code_accepted", M + "solution_member"} & c
            assert "Concise.NativeJointMembership.member_native" in c
        if name == B + "solution_scalars":
            assert {K + "accepted", K + "code_accepted", K + "certificate", M + "solution_member",
                "Concise.NativeJointReflectionCertificate.certificate", B + "full_of_member",
                B + "operators_of_full", C + "derive", T + "compact_cubic"} <= c
    routes[name] = {"direct_body_required": direct, "historical_context_group": group,
        "historical_suppliers_expected_present": sorted(contexts[group]),
        "historical_suppliers_forbidden_absent": sorted(H - contexts[group]),
        "axioms": sorted(actual_axes), "dependency_count": len(c),
        "direct_choice_operation_absent": True, "canonical_or_fixed_existence_provider_absent": True}
upstream = {}
for folder in [J / "reflection-certificate/checkpoint", J / "scalar-reconstruction/checkpoint", J / "operator-cubic/checkpoint"]:
    manifest = read(folder / "manifest.json")
    for p, h in manifest["files"].items():
        assert sha(folder / p) == h, str(folder / p)
    upstream[str(folder / "manifest.json")] = {"sha256": sha(folder / "manifest.json"), "files": len(manifest["files"])}
summary = {"status": "passed", "owned_count": len(owned),
    "owned_theorems": sum(row["kind"] == "theorem" for row in owned.values()),
    "full_graph_nodes": len(g), "union_edges": sum(map(len, edges.values())), "selected_routes": len(routes),
    "actual_imported_modules": r["actual_imported_modules"],
    "actual_import_sidecar_present_count": r["actual_import_sidecar_present_count"],
    "actual_import_sidecar_absent_count": r["actual_import_sidecar_absent_count"],
    "all_import_sidecars_presence_and_hashes_unchanged": True,
    "inputs_sha256": sha(A / "inputs.json"), "audit_result_sha256": sha(A / "result.json"),
    "axiom_distribution": dict(Counter(",".join(sorted(row["builtin_axioms"])) or "[]" for row in owned.values())),
    "source_admission_retained": True, "point_group_ops_I_explicit": True,
    "direct_choice_operation_absent": True, "quotient_conclusions_classical_choice_absent": True,
    "model_bridge_inherits_Classical_choice": True,
    "canonical_or_fixed_existence_provider_absent": True,
    "actual_member_certificate_route_present": True,
    "scalar_field_reconstructed": False, "point_group_axioms_internalized": False,
    "native_scalar_word_ring_sentence_proved": False,
    "scope": "Actual reflection membership supplies five-law truth through generic member_native and exactmeaning."
        " Existential elimination constructs its own J,K and their quotient operator scalars, with nontriviality,"
        " imaginary-square, conjugate-imaginary and the compact cubic in that same carrier."
        " The pointGroup ops/I, source admission and semantic foundations remain explicit; no choice selects witnesses.",
    "upstream_checkpoints": upstream,
    "upstream_membership_manifest_sha256": sha(checkpoint / "manifest.json"),
    "historical_context_policy_sha256": sha(J / "membership-audit/context-sets.json"),
    "main_written": False, "original_written": False}
write(A / "routes.json", routes)
write(A / "summary.json", summary)
print(json.dumps(summary, indent=2))
