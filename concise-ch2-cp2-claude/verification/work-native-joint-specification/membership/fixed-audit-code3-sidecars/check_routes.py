"""Audit fixed membership without treating retained source admission as derived."""
from pathlib import Path
from collections import Counter
import hashlib, json

A = Path(__file__).resolve().parent
M = A.parent
J = M.parent
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
r = read(A / "result.json")
assert r["status"] == "passed" and r["exit_code"] == 0
assert r["bound_sources_artifacts_unchanged"] and r["all_actual_import_artifacts_bound"]
assert r["inputs_sha256"] == sha(A / "inputs.json")
assert r["prior_and_actual_import_sets_equal"]
assert r["all_import_sidecars_presence_and_hashes_unchanged"]
assert r["all_six_prior_collector_exports_byte_identical"]
for row in read(A / "import-sidecars.json"):
    p = Path(row["path"])
    assert p.is_file() == row["exists"], p
    if row["exists"]:
        assert sha(p) == row["sha256"], p
for p, h in read(A / "inputs.json")["files"].items():
    assert sha(Path(p)) == h, p
checkpoint = J / "membership-checkpoint"
manifest = read(checkpoint / "manifest.json")
for name, h in manifest["files"].items():
    assert sha(checkpoint / name) == h, name

raw = read(A / "full-graph.json")
g = {row["name"]: row for row in raw}
assert len(g) == len(raw)
edges = {name: set(row["dependencies"]) | set(row["type_references"]) | set(row["body_references"])
         for name, row in g.items()}
assert all(row["kind"] != "missing" for row in g.values())
assert all(deps <= g.keys() for deps in edges.values())
owned = {row["name"]: row for row in read(A / "owned-axioms.json")["rows"]}
assert set(owned) == set(read(A / "compiled-inventory.json"))
assert set(owned) == {name for name, row in g.items()
                      if row["module"] == "NativeJointSpecificationSolutionMembership"}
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

S = "Concise.NativeJointSpecificationSolutionMembership."
B = "Concise.NativeJointSpecificationMembership."
N = "Concise.NativeJointMembership."
C = "Concise.NativeJointSpecificationCode."
Q = "Concise.NativeJointSpecificationCertificate."
spec = {
    "solution_member": (["admission_reproduction"], [B + "member_iff", C + "code_accepted"]),
    "solution_native": (["scalar_readout"], [B + "native_of_accepted", C + "code_accepted"]),
    "solution_full_native": (["scalar_readout"], [B + "native_full_of_accepted", C + "code_accepted"]),
    "solution_source": (["source_specification_type"], [B + "source_of_accepted", C + "code_accepted"]),
    "solution_member_at": (["orbit_admission"], [B + "member_at", S + "solution_member"]),
    "solution_history": (["full_history"], [N + "member_history", S + "solution_member"]),
    "solution_source_sections": (["source_sections", "admission_reproduction"],
                                 [N + "member_source_sections", S + "solution_member"]),
    "solution_four_returns": (["four_return"], [B + "member_four_returns", S + "solution_member"]),
    "solution_exists_of_source": (["admission_reproduction"], [B + "member_exists_of_source", C + "code_accepted"]),
}
assert set(owned) == {S + name for name in spec}, "Review any unexpected generated owner explicitly"
axes = {name for name, row in g.items() if row["kind"] == "axiom"}
assert axes <= {"propext", "Quot.sound", "Classical.choice"}
assert not H & closure(C + "code_accepted"), "Raw certificate acceptance must not import a source theorem"
assert {Q + "accepted", "Concise.NativeJointSpecificationLiteral.certificate",
        "Concise.NativeJointBooleanProofCodecs.rawCheck_encode"} <= closure(C + "code_accepted")
routes = {}
for suffix, (groups, direct) in spec.items():
    name = S + suffix
    c = closure(name)
    expected = set().union(*(contexts[group] for group in groups))
    assert H & c == expected, (name, sorted((H & c) - expected), sorted(expected - (H & c)))
    assert set(direct) <= set(g[name]["body_references"]), (name, direct)
    assert {C + "code_accepted", Q + "accepted"} <= c
    assert not any(n.startswith("Concise.NativeJointSpecificationMeaning.") for n in c)
    row = owned[name]
    assert row["equal"] and set(row["builtin_axioms"]) == set(row["memoized_axioms"]) == axes & c
    routes[name] = {"direct_body_required": direct, "historical_context_groups": groups,
        "historical_suppliers_expected_present": sorted(expected),
        "historical_suppliers_forbidden_absent": sorted(H - expected),
        "axioms": sorted(axes & c), "dependency_count": len(c),
        "actual_raw_certificate_acceptance_present": True,
        "fixed_semantic_provider_absent": True}
summary = {"status": "passed", "owned_count": len(owned), "owned_theorems": len(spec),
    "full_graph_nodes": len(g), "selected_routes": len(routes),
    "actual_imported_modules": r["actual_imported_modules"],
    "import_sidecar_present_count": r["import_sidecar_present_count"],
    "import_sidecar_absent_count": r["import_sidecar_absent_count"],
    "all_import_sidecars_presence_and_hashes_unchanged": True,
    "all_six_prior_collector_exports_byte_identical": True,
    "inputs_sha256": sha(A / "inputs.json"),
    "axiom_distribution": dict(Counter(",".join(sorted(row["builtin_axioms"])) or "[]" for row in owned.values())),
    "raw_numeric_acceptance_axioms": sorted(axes & closure(C + "code_accepted")),
    "source_admission_retained": True, "primitive_existence_proved": False,
    "primitive_unique_solution_proved": False, "axiom_free_semantic_claimed": False,
    "scope": "Fixed accepted raw proof as a reproductive member of an explicitly admitted original source."
             " Native/source meanings use prior arbitrary-code boundaries; exact admission/history/return"
             " source theorem contexts remain present. Scalar and logical foundations are not eliminated.",
    "build": read(A / "inputs.json")["membership_build"],
    "audit_result_sha256": sha(A / "result.json"),
    "upstream_membership_manifest_sha256": sha(checkpoint / "manifest.json"),
    "main_written": False, "original_written": False}
for name, value in [("routes.json", routes), ("summary.json", summary)]:
    p = A / name
    assert not p.exists()
    p.write_text(json.dumps(value, indent=2) + "\n")
print(json.dumps(summary, indent=2))
