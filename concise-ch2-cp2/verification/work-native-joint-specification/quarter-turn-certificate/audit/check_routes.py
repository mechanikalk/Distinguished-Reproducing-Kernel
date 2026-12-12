from pathlib import Path
from collections import Counter
import hashlib, json, re

A = Path(__file__).resolve().parent
D = A.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
r = read(A / "result.json")
assert r["status"] == "passed" and r["exit_code"] == 0
assert r["bound_sources_artifacts_unchanged"] and r["all_actual_import_artifacts_bound"]
assert r["inputs_sha256"] == sha(A / "inputs.json")
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
raw = read(A / "full-graph.json")
g = {v["name"]: v for v in raw}
assert len(g) == len(raw) == 15231
edges = {n: set(v["dependencies"]) | set(v["type_references"]) | set(v["body_references"]) for n, v in g.items()}
assert all(v <= g.keys() for v in edges.values())
assert all(v["kind"] != "missing" for v in g.values())
owned = {v["name"]: v for v in read(A / "owned-axioms.json")["rows"]}
assert len(owned) == 36 and set(owned) == set(read(A / "compiled-inventory.json"))
mods = {"NativeJointQuarterTurnCertificate", "NativeJointQuarterTurnMeaning"}
assert set(owned) == {n for n, v in g.items() if v["module"] in mods}
axes = {n for n, v in g.items() if v["kind"] == "axiom"}
assert axes == {"propext", "Quot.sound", "Classical.choice"}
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

P = "Concise.NativeJointQuarterTurnCertificate."
M = "Concise.NativeJointQuarterTurnMeaning."
C = "Concise.NativeJointCompanionCertificate."
E = "Concise.NativeJointExtensible."
fixed = {P + "certificate", P + "accepted", P + "addCertificate", P + "add_accepted", M + "square", M + "additive"}
allowed = {
    P + "certificate": {P + "certificate"},
    P + "accepted": {P + "certificate", P + "accepted"},
    P + "addCertificate": {P + "addCertificate"},
    P + "add_accepted": {P + "addCertificate", P + "add_accepted"},
    M + "square": {M + "square", P + "certificate", P + "accepted"},
    M + "additive": {M + "additive", P + "addCertificate", P + "add_accepted"},
}
semantic = {M + s for s in ["square_of_accepted", "additive_of_accepted", "square", "additive"]}
gates = {}
for n, row in owned.items():
    c = closure(n)
    assert row["equal"] and set(row["builtin_axioms"]) == set(row["memoized_axioms"]) == axes & c
    assert (axes & c) == (axes if n in semantic else set())
    assert fixed & c == allowed.get(n, set()), (n, fixed & c)
    assert not any(g[k]["module"].startswith("Drk") for k in c)
    assert not any(g[k]["module"].startswith("NativeJointSpecification") for k in c)
    assert not any(k.startswith("Concise.") and k.endswith((".certificate", ".accepted", ".full", ".complex_full", ".source"))
                   and k not in allowed.get(n, set()) for k in c)
    if row["module"] == "NativeJointQuarterTurnCertificate":
        assert not any(g[k]["module"].startswith("Mathlib") for k in c)
        assert not {C + "unit", C + "norm"} & c
    gates[n] = {"module": row["module"], "kind": row["kind"], "axioms": sorted(axes & c),
        "dependency_count": len(c), "fixed_providers_expected_present": sorted(fixed & c),
        "fixed_providers_forbidden_absent": sorted(fixed - c),
        "old_companion_or_adjoint_acceptance_absent": True, "source_target_theorems_absent": True}

spec = {}
def add(name, required=(), direct=()):
    spec[name] = {"required": list(required), "direct_body": list(direct)}
add(P + "quarterTurn", [C + "witness"], [C + "witness"])
add(P + "sentence", [P + "unitPhase", P + "squareEquation"], [P + "unitPhase", P + "squareEquation"])
add(P + "addSentence", [P + "addEquation"], [P + "addEquation"])
add(P + "reflectNormalized", ["Concise.NativeJointNormalizationInference.normalizedFormula",
    "Concise.NativeJointNormalizationInference.RuleCode.restoreFormula", "Concise.NativeEqualityCore.Proof.ideal"])
add(P + "squareCoordinate", [P + "reflectNormalized", P + "quarterTurn", P + "pointNeg"],
    [P + "reflectNormalized", P + "quarterTurn", P + "pointNeg"])
add(P + "addCoordinate", [P + "reflectNormalized", P + "quarterTurn", P + "pointAdd"],
    [P + "reflectNormalized", P + "quarterTurn", P + "pointAdd"])
add(P + "certificate", [P + "squareCoordinate", E + "Proof.prodExt", E + "Proof.impIntro"],
    [P + "squareCoordinate", E + "Proof.prodExt", E + "Proof.impIntro"])
add(P + "addCertificate", [P + "addCoordinate", E + "Proof.prodExt"], [P + "addCoordinate", E + "Proof.prodExt"])
for name, cert, sentence in [("accepted", "certificate", "sentence"), ("add_accepted", "addCertificate", "addSentence")]:
    add(P + name, [P + cert, P + sentence, "Concise.NativeJointCombinedCore.check"],
        [P + cert, P + sentence, "Concise.NativeJointCombinedCore.check"])
add(M + "FullQuarterTurn", [M + "QuarterTurn", M + "PointNeg"])
add(M + "FullAdditive", [M + "QuarterTurn", M + "PointAdd"])
for name, elab, full in [("sentence_meaning", "sentence_elaborates", "FullQuarterTurn"),
                         ("add_sentence_meaning", "add_sentence_elaborates", "FullAdditive")]:
    add(M + name, [M + elab, M + full, "Concise.NativeJointTypedMeaning.evalFormula"], [M + elab])
for name, meaning in [("square_of_accepted", "sentence_meaning"), ("additive_of_accepted", "add_sentence_meaning")]:
    add(M + name, [M + meaning, E + "check_sound", "Concise.NativeJointAdjointCertificateMeaning.rules_sound"],
        [M + meaning, E + "check_sound", "Concise.NativeJointAdjointCertificateMeaning.rules_sound"])
add(M + "square", [M + "square_of_accepted", P + "certificate", P + "accepted"],
    [M + "square_of_accepted", P + "certificate", P + "accepted"])
add(M + "additive", [M + "additive_of_accepted", P + "addCertificate", P + "add_accepted"],
    [M + "additive_of_accepted", P + "addCertificate", P + "add_accepted"])
routes = {}
for n, rule in spec.items():
    assert set(rule["required"]) <= closure(n), (n, set(rule["required"]) - closure(n))
    assert set(rule["direct_body"]) <= set(g[n]["body_references"]), n
    routes[n] = {**rule, **gates[n]}
headers = {mod: re.findall(r"^theorem (\w+)", (D / (mod + ".lean")).read_text(), re.M) for mod in mods}
assert sum(map(len, headers.values())) == 12
assert all("Concise." + mod + "." + name in owned for mod, names in headers.items() for name in names)
summary = {"status": "passed", "modules": 2, "owned_count": 36, "owned_theorems": 12,
    "raw_certificate_owners": 21, "all_raw_owners_empty_axioms": True,
    "full_graph_nodes": len(g), "all_owned_routes": 36, "selected_routes": len(routes),
    "actual_imported_modules": r["actual_imported_modules"],
    "axiom_distribution": dict(Counter(",".join(sorted(v["builtin_axioms"])) or "[]" for v in owned.values())),
    "arbitrary_accepted_boundaries_fixed_independent": True,
    "reuses_companion_witness_data_only": True, "unit_point_premise_present": False,
    "source_cohort_sha256": sha(D / "source-cohort.json"), "audit_result_sha256": sha(A / "result.json"),
    "scope": "Actual raw generic certificates prove the existing companion map squares to point negation"
             " under unit phase for every point, and is additive for every phase. Exact generic meanings"
             " and fixed certificate corollaries retain an explicit ComplexInterpretation.",
    "limits": ["An additive operation on point pairs, not a scalar root of -1.",
        "Conjugation means no complex-linearity assertion is made.",
        "No equality with the entire source return action is asserted.",
        "Imported scalar interpretation and Lean foundation are not discharged.",
        "No full joint acceptance or primitive uniqueness is claimed."],
    "main_written": False, "original_written": False}
for name, value in [("all-owned-route-gates.json", gates), ("route-specs.json", spec),
                    ("routes.json", routes), ("summary.json", summary)]:
    p = A / name
    assert not p.exists()
    p.write_text(json.dumps(value, indent=2) + "\n")
print(json.dumps(summary, indent=2))
