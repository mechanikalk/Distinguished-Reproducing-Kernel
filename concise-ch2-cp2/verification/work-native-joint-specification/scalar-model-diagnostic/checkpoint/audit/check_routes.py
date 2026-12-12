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
g = {row["name"]: row for row in raw}
assert len(g) == len(raw) == 15514
edges = {n: set(v["dependencies"]) | set(v["type_references"]) | set(v["body_references"])
         for n, v in g.items()}
assert all(v <= g.keys() for v in edges.values())
assert all(v["kind"] != "missing" for v in g.values())
owned = {row["name"]: row for row in read(A / "owned-axioms.json")["rows"]}
assert len(owned) == 28 and set(owned) == set(read(A / "compiled-inventory.json"))
assert set(owned) == {n for n, v in g.items() if v["module"] == "NativeJointRealScalarDiagnostic"}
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

P = "Concise.NativeJointRealScalarDiagnostic."
pure = {P + x for x in ["imaginaryUnitSentence", "imaginaryUnitTyped", "imaginary_unit_elaborates", "imaginary_unit_meaning"]}
for n, row in owned.items():
    c = closure(n)
    assert row["equal"] and set(row["builtin_axioms"]) == set(row["memoized_axioms"]) == axes & c
    assert (axes & c) == (set() if n in pure else axes)
    assert not any(g[k]["module"].startswith("Drk") for k in c)
    assert not any(k.startswith("Concise.") and k.endswith((".certificate", ".accepted", ".full", ".complex_full", ".source")) for k in c)
    assert not any(g[k]["module"] in {"NativeJointSpecificationCertificate", "NativeJointSpecificationMeaning",
        "NativeJointSpecificationCode", "NativeJointSpecificationMembership", "NativeJointSpecificationSolutionMembership"} for k in c)
    if n in pure:
        assert not any(g[k]["module"].startswith("Mathlib") for k in c)

spec = {}
def add(suffix, required=(), direct=()):
    spec[P + suffix] = {"required": list(required), "direct_body": list(direct)}
add("realOps", ["Real", "id"])
add("realInterpretation", [P + "realOps", "Complex.ofReal", "Complex.ofReal_injective",
    "Complex.ofReal_zero", "Complex.ofReal_one", "Complex.ofReal_neg", "Complex.ofReal_add",
    "Complex.ofReal_mul", "Complex.ofReal_inv", "Complex.conj_ofReal"],
    [P + "realOps", "Complex.ofReal", "Complex.ofReal_injective", "Complex.ofReal_inv"])
add("complexInterpretation", [P + "complexOps", "id"])
add("real_combined_rules_sound", ["Concise.NativeJointAdjointCertificateMeaning.rules_sound", P + "realInterpretation"],
    ["Concise.NativeJointAdjointCertificateMeaning.rules_sound", P + "realInterpretation"])
for name, model in [("real_finite_rules_sound", "realInterpretation"), ("complex_finite_rules_sound", "complexInterpretation")]:
    add(name, ["Concise.NativeJointFiniteAdjointCertificateMeaning.rules_sound", P + model],
        ["Concise.NativeJointFiniteAdjointCertificateMeaning.rules_sound", P + model])
for name, model in [("real_whole_sentence_of_accepted", "realInterpretation"),
                    ("complex_whole_sentence_of_accepted", "complexInterpretation")]:
    add(name, ["Concise.NativeJointSpecificationSoundness.generic_of_accepted", P + model],
        ["Concise.NativeJointSpecificationSoundness.generic_of_accepted", P + model])
add("no_real_square_neg_one", ["mul_self_nonneg"])
add("complex_square_neg_one", ["Complex.I", "Complex.I_mul_I"], ["Complex.I", "Complex.I_mul_I"])
add("no_bijective_operation_identification", [P + "no_real_square_neg_one", "Complex.I_mul_I"],
    [P + "no_real_square_neg_one", "Complex.I_mul_I"])
add("real_readout_not_surjective", [P + "no_bijective_operation_identification", P + "realInterpretation"],
    [P + "no_bijective_operation_identification", P + "realInterpretation"])
add("imaginary_unit_elaborates", [P + "imaginaryUnitSentence", P + "imaginaryUnitTyped"])
add("imaginary_unit_meaning", [P + "imaginary_unit_elaborates", "Concise.NativeJointTypedMeaning.evalFormula"],
    [P + "imaginary_unit_elaborates"])
add("real_imaginary_unit_false", [P + "no_real_square_neg_one", P + "imaginary_unit_meaning"],
    [P + "no_real_square_neg_one", P + "imaginary_unit_meaning"])
add("complex_imaginary_unit_true", [P + "complex_square_neg_one", P + "imaginary_unit_meaning"],
    [P + "complex_square_neg_one", P + "imaginary_unit_meaning"])
add("no_accepted_imaginary_unit", [P + "real_imaginary_unit_false", P + "real_finite_rules_sound",
    "Concise.NativeJointBooleanChecker.check_sound"], [P + "real_imaginary_unit_false",
    P + "real_finite_rules_sound", "Concise.NativeJointBooleanChecker.check_sound"])
gates = {n: {"kind": row["kind"], "axioms": sorted(axes & closure(n)),
    "dependency_count": len(closure(n)), "old_source_theorem_dependencies": [],
    "fixed_certificate_providers_present": [], "arbitrary_accepted_boundary_only": True}
    for n, row in owned.items()}
routes = {}
for n, rule in spec.items():
    assert set(rule["required"]) <= closure(n), (n, set(rule["required"]) - closure(n))
    assert set(rule["direct_body"]) <= set(g[n]["body_references"]), n
    routes[n] = {**rule, **gates[n]}
source = D / "NativeJointRealScalarDiagnostic.lean"
headers = re.findall(r"^theorem (\w+)", source.read_text(), re.M)
assert len(headers) == 14 and all(P + n in owned for n in headers)
summary = {"status": "passed", "modules": 1, "owned_count": 28, "owned_theorems": 22,
    "public_source_theorems": 14, "generated_proof_helpers": 8, "full_graph_nodes": len(g),
    "all_owned_routes": 28, "selected_routes": len(routes), "actual_imported_modules": r["actual_imported_modules"],
    "axiom_distribution": dict(Counter(",".join(sorted(v["builtin_axioms"])) or "[]" for v in owned.values())),
    "all_owned_fixed_certificate_independent": True, "old_Drk_source_dependencies": [],
    "source_cohort_sha256": sha(D / "source-cohort.json"), "audit_result_sha256": sha(A / "result.json"),
    "scope": "The current scalar-rule interface admits the real identity-star embedding into complex scalars."
             " Both generic whole-sentence consequences remain conditional on an arbitrary accepted proof."
             " The encoded scalar existence statement x*x=-1 separates the real and complex interpretations"
             " and has no accepted proof under these shared sound rules. No bijective identification"
             " preserving 0,1,neg,mul exists between the two scalar carriers.",
    "limits": ["Imported real/complex substrate and standard Lean axioms remain.",
        "Not a second complete CH² geometry or refutation of primitive/gauge uniqueness.",
        "Does not rule out constructing complex structure or an extension from geometric quarter-turns.",
        "No fixed full joint certificate is imported or proved here."],
    "main_written": False, "original_written": False}
for name, value in [("all-owned-route-gates.json", gates), ("route-specs.json", spec),
                    ("routes.json", routes), ("summary.json", summary)]:
    p = A / name
    assert not p.exists()
    p.write_text(json.dumps(value, indent=2) + "\n")
print(json.dumps(summary, indent=2))
