from pathlib import Path
from collections import Counter
import hashlib, json, re

A = Path(__file__).resolve().parent
J = A.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
r = read(A / "result.json")
assert r["status"] == "passed" and r["exit_code"] == 0
assert r["mathlib_or_drk_modules"] == []
assert all(r[k] for k in ["bound_files_unchanged", "original_sources_artifacts_unchanged", "all_imported_primary_artifacts_bound"])
assert r["inputs_sha256"] == sha(A / "inputs.json")
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
raw = read(A / "full-graph.json")
g = {row["name"]: row for row in raw}
assert len(g) == len(raw) == 1192
edges = {n: set(v["dependencies"]) | set(v["type_references"]) | set(v["body_references"]) for n, v in g.items()}
assert all(v <= g.keys() for v in edges.values())
assert all(v["kind"] != "missing" for v in g.values())
owned = {row["name"]: row for row in read(A / "owned-axioms.json")["rows"]}
assert len(owned) == 32 and set(owned) == set(read(A / "compiled-inventory.json"))
assert set(owned) == {n for n, v in g.items() if v["module"] == "NativeJointOutputExistenceCertificate"}
axes = {n for n, v in g.items() if v["kind"] == "axiom"}
assert not axes
cache = {}
def closure(name):
    if name not in cache:
        seen, pending = set(), [name]
        while pending:
            n = pending.pop()
            if n not in seen:
                seen.add(n)
                pending.extend(edges[n])
        cache[name] = seen
    return cache[name]

P = "Concise.NativeJointOutputExistenceCertificate."
S = "Concise.NativeJointSentence."
E = "Concise.NativeJointExtensible."
F = "Concise.NativeJointFiniteAdjointCertificate."
AD = "Concise.NativeJointAdjointCertificate."
fixed = {P + "accepted", F + "accepted", AD + "accepted"}
raw_children = {F + "certificate", AD + "certificate"}
for n, row in owned.items():
    c = closure(n)
    assert row["equal"] and not row["builtin_axioms"] and not row["memoized_axioms"]
    assert not any(g[k]["module"].startswith(("Mathlib", "Drk")) for k in c)
    assert not (fixed - {n}) & c
    assert not any("Complex" in g[k]["module"] or "Semantics" in g[k]["module"]
                   or g[k]["module"].endswith(("Meaning", "Membership")) for k in c)
    assert not any(g[k]["module"].startswith("NativeJointSpecification") for k in c)
assert raw_children <= closure(P + "certificate")
assert P + "certificate" in closure(P + "accepted")
assert F + "accepted" not in closure(P + "accepted")

spec = {}
def add(suffix, required=(), direct=()):
    spec[P + suffix] = {"required": list(required), "direct_body": list(direct)}
add("sentence", [S + "generated", S + "admitted", S + "companionRelation", S + "relation", P + "outputWitness"],
    [S + "generated", S + "admitted", S + "companionRelation", S + "relation", P + "outputWitness"])
add("q00", [S + "pair00", S + "trace"])
add("q11", [S + "pair11", S + "trace"])
add("adjointReturn", [AD + "applyAdjoint", P + "q00", P + "q01", P + "q10", P + "q11"])
add("outputWitness", [P + "returnedKernel", P + "pulledContent", S + "phase", S + "applyReturn"],
    [P + "returnedKernel", P + "pulledContent", S + "phase", S + "applyReturn"])
add("normalizeTo", ["Concise.NativeJointNormalizationInference.normalizedFormula",
    "Concise.NativeJointNormalizationInference.RuleCode.restoreFormula",
    "Concise.NativeJointNormalizationInference.RuleCode.normalizeFormula"])
add("rowIdentity", [F + "certificate", AD + "certificate", "Concise.NativeJointCertificateBuilders.specialize",
    "Concise.NativeJointFiniteInference.RuleCode.sumMap", "Concise.NativeJointFiniteInference.inferRule"],
    [F + "certificate", "Concise.NativeJointCertificateBuilders.specialize",
    "Concise.NativeJointFiniteInference.RuleCode.sumMap", "Concise.NativeJointFiniteInference.inferRule"])
add("presentedPullback", [P + "rowIdentity", E + "Proof.funExt", P + "normalizeTo"])
add("presentationProof", [P + "presentedPullback", E + "Proof.eqSubst"],
    [P + "presentedPullback", E + "Proof.eqSubst"])
add("generatedWithRows", [P + "mapRows", P + "presentationProof", E + "Proof.exIntro"],
    [P + "mapRows", P + "presentationProof", E + "Proof.exIntro"])
add("generatedAtIndex", [S + "generated", P + "generatedWithRows", E + "Proof.exElim"],
    [S + "generated", P + "generatedWithRows", E + "Proof.exElim"])
add("allPresentations", [S + "movedRowsSection", P + "presentationProof"],
    [S + "movedRowsSection", P + "presentationProof"])
add("fields", [S + "outputFields", P + "allPresentations", P + "computationalEquality", E + "Proof.allIntro"])
add("body", [P + "generatedAtIndex", P + "fields", E + "Proof.hyp", E + "Proof.exIntro"],
    [P + "generatedAtIndex", P + "fields", E + "Proof.hyp", E + "Proof.exIntro"])
add("certificate", [P + "body", F + "certificate", AD + "certificate"], [P + "body"])
add("builder_succeeded", [P + "body"], [P + "body"])
add("sentence_well_formed", [P + "sentence", "Concise.NativeJointSyntax.wellFormed"])
add("accepted", [P + "certificate", P + "sentence", E + "check", F + "inferRule"],
    [P + "certificate", P + "sentence", E + "check", F + "inferRule"])
gates = {}
for n, row in owned.items():
    c = closure(n)
    gates[n] = {"kind": row["kind"], "axioms": [], "dependency_count": len(c),
        "raw_child_certificates_present": sorted(raw_children & c),
        "acceptance_provider_hits": sorted(fixed & c), "nonself_acceptance_providers_absent": True,
        "source_semantic_or_mathlib_provider_absent": True}
routes = {}
for n, rule in spec.items():
    assert set(rule["required"]) <= closure(n), (n, set(rule["required"]) - closure(n))
    assert set(rule["direct_body"]) <= set(g[n]["body_references"]), n
    routes[n] = {**rule, **gates[n]}
source = A / "imports/NativeJointOutputExistenceCertificate.lean"
headers = re.findall(r"^theorem (\w+)", source.read_text(), re.M)
assert set(headers) == {"builder_succeeded", "sentence_well_formed", "accepted"}
assert all(P + n in owned for n in headers)
summary = {"status": "passed", "modules": 1, "owned_count": 32, "owned_theorems": 3,
    "full_graph_nodes": 1192, "all_owned_routes": 32, "selected_routes": len(routes),
    "local_source_dependencies": 26, "actual_imported_modules": r["actual_imported_modules"],
    "axiom_distribution": dict(Counter(",".join(sorted(v["builtin_axioms"])) or "[]" for v in owned.values())),
    "all_raw_owners_empty_axioms": True, "uses_raw_children_not_child_acceptance_theorems": True,
    "no_mathlib_or_drk_imports": True,
    "source_cohort_sha256": sha(A / "source-cohort.json"), "audit_result_sha256": sha(A / "result.json"),
    "scope": "Full raw output-relation construction for both faces and arbitrary section index type,"
             " conditional on generated input, input admission and a supplied shared companion."
             " Exact trace-adjusted matrix, whole kernel, phase, transformed direction, generated"
             " adjoint-pullback content and every finite presentation. This audit supplies no whole"
             " joint acceptance, primitive existence, primitive uniqueness or scalar-foundation derivation.",
    "full_joint_acceptance_claimed": False, "primitive_realization_uniqueness_claimed": False,
    "main_written": False, "original_written": False}
for name, value in [("all-owned-route-gates.json", gates), ("route-specs.json", spec),
                    ("routes.json", routes), ("summary.json", summary)]:
    p = A / name
    assert not p.exists()
    p.write_text(json.dumps(value, indent=2) + "\n")
print(json.dumps(summary, indent=2))
