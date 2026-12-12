"""Exact owner and source-context gates for the existing-datum conditional geometric-halving member."""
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
assert r["all_bound_files_unchanged"] and r["import_sets_equal"]
assert r["sidecar_hashes_and_absences_unchanged"]
assert r["inputs_sha256"] == sha(A / "inputs.json")
inputs = read(A / "inputs.json")
for p, h in inputs["files"].items():
    assert sha(Path(p)) == h, p
for row in read(A / "import-sidecars.json"):
    p = Path(row["path"])
    assert p.is_file() == row["exists"], p
    if row["exists"]:
        assert sha(p) == row["sha256"] == inputs["files"][str(p)], p
roots = [Path(p) for p in inputs["LEAN_PATH"].split(":" )] + [Path("/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/lib/lean")]
resolved = read(A / "resolved-imports.json")
assert len(resolved) == r["actual_imported_modules"]
assert {row["module"] for row in resolved} == set(read(A / "imported-modules.json"))
assert len(read(A / "import-sidecars.json")) == 4 * len(resolved)
for row in resolved:
    rel = Path(row["module"].replace(".", "/") + ".olean")
    p = next(home / rel for home in roots if (home / rel).is_file())
    assert str(p) == row["artifact"] and sha(p) == row["sha256"] == inputs["files"][str(p)]
for module, build in [("NativeJointConditionalHalving", "raw-build-1"),
                      ("NativeJointConditionalHalvingMeaning", "meaning-build-1"),
                      ("NativeJointConditionalHalvingCode", "code-build-1"),
                      ("NativeJointConditionalHalvingMembership", "membership-build-1")]:
    B = D / build
    result = read(B / "result.json")
    assert result["exit_code"] == 0 and result["bound_inputs_unchanged"]
    if module.endswith(("Code", "Membership")):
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
    if row["module"] in {"NativeJointConditionalHalving", "NativeJointConditionalHalvingMeaning",
                         "NativeJointConditionalHalvingCode", "NativeJointConditionalHalvingMembership"}}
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

C = "Concise.NativeJointConditionalHalvingCode."
M = "Concise.NativeJointConditionalHalvingMembership."
N = "Concise.NativeJointMembership."
T = "Concise.NativeJointConditionalHalving."
E = "Concise.NativeJointConditionalHalvingMeaning."
code_spec = {
    "RuleCode": ["Concise.NativeJointCombinedCore.RuleCode", "Concise.NativeJointFiniteInference.RuleCode"],
    "inferRule": ["Concise.NativeJointRuleUnion.infer", "Concise.NativeJointCombinedCore.inferRule",
                  "Concise.NativeJointFiniteInference.inferRule"],
    "certificate": ["Concise.NativeJointCertificateBuilders.mapRule", "Sum.inl", T + "geometricCertificate"],
    "codec": ["Concise.NativeJointRuleCodecs.finiteCombinedCodec"],
    "formulaCode": ["Concise.NativeJointCodecs.encodeFormula", T + "geometricSentence"],
    "proofCode": ["Concise.NativeJointExtendedCodecs.encodeProof", C + "certificate"],
    "checkCode": ["Concise.NativeJointBooleanProofCodecs.rawCheck", C + "inferRule"],
    "accepted": ["of_decide_eq_true", "Concise.NativeJointBooleanChecker.check", C + "certificate"],
    "formula_decodes": ["Concise.NativeJointCodecs.decodeFormula_encode", T + "geometricSentence"],
    "proof_decodes": ["Concise.NativeJointExtendedCodecs.decodeProof_encode", C + "certificate"],
    "code_accepted": ["Concise.NativeJointBooleanProofCodecs.rawCheck_encode", C + "accepted"],
}
member_spec = {
    "Member": (["source_state_type"], [N + "Member", C + "proofCode", T + "geometricSentence"]),
    "member_iff": (["admission_reproduction"], [N + "member_iff", C + "code_accepted"]),
    "solution_member": (["admission_reproduction"], [M + "member_iff"]),
    "solution_native": (["scalar_readout"], [N + "accepted_sound", C + "code_accepted"]),
    "solution_full_native": (["scalar_readout"], [E + "sentence_meaning", M + "solution_native"]),
    "solution_member_at": (["orbit_admission"], [N + "member_at", M + "solution_member"]),
    "solution_history": (["full_history"], [N + "member_history", M + "solution_member"]),
    "solution_source_sections": (["source_sections", "admission_reproduction"],
                                 [N + "member_source_sections", M + "solution_member"]),
    "solution_four_returns": (["four_return"], [N + "member_four_returns", M + "solution_member"]),
    "solution_exists_of_source": (["admission_reproduction"], [N + "member_exists_of_source", C + "code_accepted"]),
}
raw_spec = {
    "reflectGuarded.match_1": [],
    "P": ["Concise.NativeJointExtensible.Proof", "Concise.NativeJointCombinedCore.RuleCode"],
    "A": ["Concise.NativeGeometryCore.Term"],
    "nonzeroTwo": ["Concise.NativeJointSyntax.Formula.imp", "Concise.NativeJointHalvingGuardDiagnostic.twoTerm"],
    "sentence": [T + "nonzeroTwo", "Concise.NativeJointHalvingGuardDiagnostic.sentence"],
    "reflectGuarded": ["Concise.NativeJointNormalizationInference.normalizedFormula", "Concise.NativeJointScalarReflectionCore.RuleCode.mk"],
    "addCoordinate": [T + "reflectGuarded", "Concise.NativeJointHalvingGuardDiagnostic.witness"],
    "doubleCoordinate": [T + "reflectGuarded", "Concise.NativeJointHalvingGuardDiagnostic.witness"],
    "commuteCoordinate": [T + "reflectGuarded", "Concise.NativeJointHalvingGuardDiagnostic.witness", "Concise.NativeJointOperatorCertificate.witness"],
    "certificate": [T + "addCoordinate", T + "doubleCoordinate", T + "commuteCoordinate"],
    "sentence_well_formed": ["of_decide_eq_true", T + "sentence"],
    "accepted": ["of_decide_eq_true", "Concise.NativeJointCombinedCore.check", T + "certificate"],
    "zeroPoint": ["Concise.NativeJointSyntax.Term.pair", "Concise.NativeJointSyntax.Term.zero"],
    "diagonal": ["Concise.NativeJointSyntax.Term.pair", "Concise.NativeJointSyntax.Term.one"],
    "norm": ["Concise.NativeJointSyntax.Term.star", "Concise.NativeJointSyntax.Term.mul"],
    "anisotropyBody": [T + "norm", T + "zeroPoint"],
    "anisotropy": [T + "anisotropyBody", "Concise.NativeJointSyntax.Formula.all"],
    "diagonalNonzero": [T + "diagonal", T + "zeroPoint", "Concise.NativeJointSyntax.Formula.imp", "Concise.NativeJointSyntax.Formula.falsity"],
    "geometricGuardSentence": [T + "anisotropy", T + "diagonalNonzero", T + "nonzeroTwo"],
    "geometricGuardCertificate": [T + "reflectGuarded", T + "anisotropyBody", "Concise.NativeJointExtensible.Proof.allElim", "Concise.NativeJointExtensible.Proof.hyp"],
    "geometricSentence": [T + "anisotropy", T + "diagonalNonzero", "Concise.NativeJointHalvingGuardDiagnostic.sentence"],
    "geometricCertificate": [T + "certificate", T + "geometricGuardCertificate", "Concise.NativeJointExtensible.Proof.impElim"],
    "geometric_guard_well_formed": ["of_decide_eq_true", T + "geometricGuardSentence"],
    "geometric_guard_accepted": ["of_decide_eq_true", T + "geometricGuardCertificate"],
    "geometric_well_formed": ["of_decide_eq_true", T + "geometricSentence"],
    "geometric_accepted": ["of_decide_eq_true", T + "geometricCertificate"],
}
meaning_spec = {
    "Halving": ["Exists", "And", "Concise.NativeJointQuarterTurnMeaning.QuarterTurn"],
    "Anisotropic": ["Eq", "Concise.NativeJointTypedMeaning.ScalarOps.star"],
    "DiagonalNonzero": ["Ne"],
    "Full": [E + "Anisotropic", E + "DiagonalNonzero", E + "Halving"],
    "sentenceTyped": ["Concise.NativeJointElaboration.elaborateFormula", T + "geometricSentence"],
    "sentence_elaborates": ["rfl"],
    "sentence_meaning": [E + "sentence_elaborates", E + "sentenceTyped"],
    "full_of_accepted": [E + "sentence_meaning", "Concise.NativeJointExtensible.check_sound",
                           "Concise.NativeJointAdjointCertificateMeaning.rules_sound"],
    "conditional_halving": [E + "full_of_accepted", T + "geometricCertificate", T + "geometric_accepted"],
}
assert set(owned) == ({C + n for n in code_spec} | {M + n for n in member_spec} |
                      {T + n for n in raw_spec} | {E + n for n in meaning_spec})
axes = {name for name, row in g.items() if row["kind"] == "axiom"}
assert axes == {"propext", "Quot.sound", "Classical.choice"}
forbidden_imported_fixed = {
    "Concise.NativeJointOperatorCertificate.accepted", "Concise.NativeJointOperatorCertificate.certificate",
    "Concise.NativeJointOperatorMeaning.exists_operator", "Concise.NativeJointOperatorMeaning.exists_of_accepted",
    "Concise.NativeJointQuarterTurnCertificate.accepted", "Concise.NativeJointQuarterTurnCertificate.add_accepted",
    "Concise.NativeJointQuarterTurnMeaning.square", "Concise.NativeJointQuarterTurnMeaning.additive"}
assert not forbidden_imported_fixed & g.keys()
assert not any(n.startswith("Concise.NativeJointSpecificationMeaning.") or
               n.startswith("Concise.NativeJointSpecificationCertificate.") or
               n.startswith("Concise.NativeJointOperatorReflection") for n in g)
routes = {}
for name, row in owned.items():
    c = closure(name)
    actual_axes = axes & c
    assert row["equal"] and set(row["builtin_axioms"]) == set(row["memoized_axioms"]) == actual_axes
    groups = ["none"]
    if name.startswith(C) or name.startswith(T):
        direct = code_spec[name[len(C):]] if name.startswith(C) else raw_spec[name[len(T):]]
        assert not actual_axes and not H & c
        assert not any(g[n]["module"].startswith(("Mathlib", "Drk")) for n in c)
        if name.startswith(C):
            assert not {T + "accepted", T + "geometric_accepted", T + "geometric_guard_accepted", E + "conditional_halving", E + "full_of_accepted"} & c
    elif name.startswith(E):
        suffix = name[len(E):]
        direct = meaning_spec[suffix]
        assert not H & c
        if suffix in {"full_of_accepted", "conditional_halving"}:
            assert actual_axes == axes
        else:
            assert not actual_axes
        if suffix == "full_of_accepted":
            assert not {T + "geometricCertificate", T + "geometric_accepted", T + "accepted", E + "conditional_halving"} & c
            assert not any(n.startswith(C) or n.startswith(M) for n in c)
        if suffix == "conditional_halving":
            assert {T + "geometricCertificate", T + "geometric_accepted", E + "full_of_accepted"} <= c
            assert not any(n.startswith(C) or n.startswith(M) for n in c)
    else:
        groups, direct = member_spec[name[len(M):]]
        assert actual_axes == axes
        assert not {T + "accepted", T + "geometric_accepted", T + "geometric_guard_accepted", E + "conditional_halving", E + "full_of_accepted"} & c
        if name != M + "Member":
            assert {C + "accepted", C + "code_accepted", C + "certificate",
                    T + "geometricCertificate", "Concise.NativeJointCertificateBuilders.mapRule"} <= c
    expected = set().union(*(contexts[group] for group in groups))
    assert H & c == expected, (name, sorted((H & c) - expected), sorted(expected - (H & c)))
    assert set(direct) <= set(g[name]["body_references"]), (name, direct, g[name]["body_references"])
    routes[name] = {"direct_body_required": direct, "historical_context_groups": groups,
        "historical_suppliers_expected_present": sorted(expected),
        "historical_suppliers_forbidden_absent": sorted(H - expected),
        "axioms": sorted(actual_axes), "dependency_count": len(c),
        "imported_fixed_target_suppliers_absent": True}
summary = {"status": "passed", "owned_count": len(owned),
    "owned_theorems": sum(row["kind"] == "theorem" for row in owned.values()),
    "raw_certificate_owners": len(raw_spec), "meaning_owners": len(meaning_spec),
    "raw_code_owners": len(code_spec), "semantic_member_owners": len(member_spec),
    "full_graph_nodes": len(g), "union_edges": sum(map(len, edges.values())), "selected_routes": len(routes),
    "actual_imported_modules": r["actual_imported_modules"],
    "actual_import_sidecar_present_count": r["sidecar_present_count"],
    "actual_import_sidecar_absent_count": r["sidecar_absent_count"],
    "all_import_sidecars_presence_and_hashes_unchanged": True,
    "inputs_sha256": sha(A / "inputs.json"), "audit_result_sha256": sha(A / "result.json"),
    "axiom_distribution": dict(Counter(",".join(sorted(row["builtin_axioms"])) or "[]" for row in owned.values())),
    "actual_mapped_certificate_acceptance_axioms": [], "numeric_code_acceptance_axioms": [],
    "same_execution_datum": True, "source_admission_retained": True,
    "point_group_axioms_internalized": False, "scalar_sort_unchanged": True,
    "primitive_existence_proved": False, "scalar_field_reconstructed": False,
    "axiom_free_semantic_claimed": False, "numeral_codes_materialized": False,
    "anisotropy_antecedent_retained": True, "diagonal_nonzero_antecedent_retained": True,
    "unconditional_native_halving_proved": False, "unconditional_native_anisotropy_proved": False,
    "unconditional_native_diagonal_nonzero_proved": False, "calculus_changed": False,
    "source_cohort_sha256": sha(D / "source-cohort.json"),
    "scope": "The exact closed conditional anisotropy -> diagonalNonzero -> halving and its independently mapped proof are checked members of the unchanged execution datum under original source admission. Both geometric antecedents remain in native meaning. No unconditional native H, anisotropy, diagonal separation or new rule is claimed.",
    "upstream_membership_manifest_sha256": sha(checkpoint / "manifest.json"),
    "historical_context_policy_sha256": sha(J / "membership-audit/context-sets.json"),
    "main_written": False, "original_written": False}
write(A / "routes.json", routes)
write(A / "summary.json", summary)
print(json.dumps(summary, indent=2))
