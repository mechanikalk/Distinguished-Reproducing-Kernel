"""Run the candidate checker gates using fresh graph metadata and only actual fresh AX rows."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
import ast
import hashlib
import json

D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
contract = read(D / "kernel-final-contract.json")
A = D.parent / contract["audit_directory"]
preparation = read(D / "checker-preparation.json")
assert preparation["checker_sha256"] == sha(D / "check_concise.py")
assert preparation["contract_sha256"] == sha(D / "kernel-final-contract.json")
for relative, digest in contract["inputs_sha256"].items():
    assert sha(D.parent / relative) == digest, relative

def load(path):
    scope = {"__file__": str(path), "__name__": "private_kernel_preflight"}
    exec(compile(path.read_text(), str(path), "exec"), scope)
    return scope

candidate = load(D / "check_concise.py")
lower = load(D / "check_concise.lower-staged.py")
metadata = read(A / "local-references-raw.json")
assert all("axioms" not in row and "axioms_audited" not in row for row in metadata)
fresh = read(A / "owned-axioms.json")
assert fresh["status"] == "passed"
fresh_by = {row["name"]: row for row in fresh["rows"]}
assert len(fresh_by) == len(fresh["rows"]) == 91
rows = []
for row in metadata:
    query = fresh_by.get(row["name"])
    if query:
        assert query["equal"] and query["builtin_axioms"] == query["memoized_axioms"]
        assert query["kind"] == row["kind"] and query["module"] == row["module"]
    rows.append({**row, "axioms_audited": query is not None,
                 "axioms": sorted(query["builtin_axioms"]) if query else []})
by = {row["name"]: row for row in rows}
assert len(by) == len(rows)
assert sum(row["axioms_audited"] for row in rows) == 91
# Empty lists on the other rows are explicitly unaudited and never passed off as AX results.
sources = contract["sources_sha256"]
geometry = candidate["geometric_construction_audit"](rows)
kernel = candidate["kernel_pairing_audit"](rows, geometry, sources)
assert kernel["owned_declaration_count"] == 69
assert set(candidate["KERNEL_PAIRING_OWNED"]) <= fresh_by.keys()

# The old guards still use the full fresh graph. Only already-reviewed lower sets change.
lower_geometry = lower["geometric_construction_audit"](metadata)
for root, value in lower_geometry["routes"].items():
    assert geometry["routes"][root] == value, root
kernel_ordinary = set(kernel["routes"])
assert geometry["routes"].keys() - lower_geometry["routes"].keys() == kernel_ordinary
for function in ["domain_frame_specs", "scope_frame_bisector_specs", "calibration_bisector_specs",
                 "incidence_validity_specs", "structural_solution_specs"]:
    assert candidate[function](by) == lower[function](by), function
certificate = candidate["certificate_route_audit"](rows)
assert len(certificate) == 122
incidence = candidate["incidence_validity_specs"](by)
assert len(incidence) == 45
assert Counter(config["group"] for config in incidence.values()) == {
    "bridge": 14, "actual_proof": 5, "consumer": 20, "lower_data": 6}
cache = {}
def closure(root):
    if root not in cache:
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            reached.add(name)
            pending.extend(by[name]["type_references"])
            pending.extend(by[name]["body_references"])
        cache[root] = reached
    return cache[root]

old_replay = read(D / "lower-route-replay.json")
lower_preflight = read(D / "lower-checker-preflight.json")
changed_sets = {tuple(row["path"]): row for row in lower_preflight["changed_old_gate_sets"]}
replayed = []
for previous in old_replay["all_rows"]:
    root, path = previous["root"], previous["path"]
    revised = changed_sets.get(tuple(path))
    required = set(revised["new_required"] if revised else previous["old_required"])
    forbidden = set(revised["new_forbidden"] if revised else previous["old_forbidden"])
    direct = {name for value in previous["old_direct_body_fields"].values() for name in value}
    reached = closure(root)
    assert required <= reached and not forbidden & reached and direct <= set(by[root]["body_references"]), path
    assert len(reached) == previous["new_dependency_count"], path
    assert set(previous["old_forbidden"]) <= forbidden, path
    replayed.append({"path": path, "root": root, "local_dependency_count": len(reached),
                     "required_present": sorted(required), "forbidden_absent": sorted(forbidden),
                     "direct_body_required_present": sorted(direct)})
assert len(replayed) == 608
for root, config in incidence.items():
    reached = closure(root)
    assert set(config["required"]) <= reached
    assert not config["forbidden_expanded"] & reached
    assert set(config["direct_body"]) <= set(by[root]["body_references"])
lower_contract = read(D / "lower-checker-contract.json")
for name, spec in lower_contract["split_owned_contract"].items():
    row = by[name]
    assert row["axioms_audited"] and row["module"] == spec["module"] and row["kind"] == spec["kind"]
    assert row["axioms"] == sorted(spec["axioms"])
for name in lower_contract["new_lower_data_specs"]:
    row = by[name]
    assert row["axioms_audited"] and row["kind"] == "theorem"
    assert row["axioms"] == sorted(candidate["ALLOWED"])

negative = []
def must_reject(label, action):
    try:
        action()
    except candidate["AuditError"] as error:
        negative.append({"case": label, "rejected": True, "error": str(error)})
    else:
        raise AssertionError("Negative gate accepted: " + label)

specs = candidate["kernel_pairing_specs"](by)
root = next(name for name, spec in specs.items() if not spec["diagnostic_only"] and spec["forbidden_expanded"])
forbidden = sorted(specs[root]["forbidden_expanded"])[0]
altered = [dict(row, type_references=row["type_references"] + [forbidden])
           if row["name"] == root else row for row in rows]
must_reject("Forbidden dependency reintroduced through a theorem TYPE", lambda:
            candidate["geometric_construction_audit"](altered))
name = next(iter(candidate["KERNEL_PAIRING_OWNED"]))
altered = [dict(row, axioms_audited=False) if row["name"] == name else row for row in rows]
must_reject("Unaudited new owner cannot satisfy AX contract", lambda:
            candidate["kernel_pairing_audit"](altered, geometry, sources))
altered = [dict(row, axioms=["sorryAx"]) if row["name"] == name else row for row in rows]
must_reject("Unexpected new owner axiom", lambda:
            candidate["kernel_pairing_audit"](altered, geometry, sources))
must_reject("Incomplete source cohort", lambda:
            candidate["kernel_pairing_audit"](rows, geometry, list(sources)[1:]))
root = next(name for name, spec in specs.items() if not spec["diagnostic_only"] and spec["direct_body"])
direct = specs[root]["direct_body"][0]
altered = [dict(row, body_references=[n for n in row["body_references"] if n != direct])
           if row["name"] == root else row for row in rows]
must_reject("Missing required direct proof-body supplier", lambda:
            candidate["kernel_pairing_audit"](altered, geometry, sources))
diagnostics = {name: spec for name, spec in specs.items() if spec["diagnostic_only"]}
assert len(diagnostics) == 1
diagnostic_root = next(iter(diagnostics))
original_contract = candidate["KERNEL_PAIRING_ROUTE_SPECS"]
modified_contract = deepcopy(original_contract)
assert modified_contract[diagnostic_root]["diagnostic_expected_present"]
modified_contract[diagnostic_root]["diagnostic_expected_present"] = []
candidate["KERNEL_PAIRING_ROUTE_SPECS"] = modified_contract
must_reject("Known compact-history dependency cannot be erased", lambda:
            candidate["kernel_pairing_audit"](rows, geometry, sources))
candidate["KERNEL_PAIRING_ROUTE_SPECS"] = original_contract

baseline_ast = ast.parse((D / "baseline/check_concise.py").read_text())
final_ast = ast.parse((D / "check_concise.py").read_text())
old_functions = {n.name: n for n in baseline_ast.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: n for n in final_ast.body if isinstance(n, ast.FunctionDef)}
allowed_changes = {"audit", "geometric_construction_audit", "incidence_validity_specs", "incidence_validity_audit"}
assert new_functions.keys() - old_functions.keys() == {"kernel_pairing_specs", "kernel_pairing_audit"}
for name, node in old_functions.items():
    if name not in allowed_changes:
        assert ast.dump(node) == ast.dump(new_functions[name]), name
for relative, digest in contract["inputs_sha256"].items():
    assert sha(D.parent / relative) == digest, relative
result = {
    "status": "passed-private-checker-preflight", "main_applied": False,
    "checker_sha256": sha(D / "check_concise.py"),
    "contract_sha256": sha(D / "kernel-final-contract.json"),
    "fresh_graph_sha256": sha(A / "local-references-raw.json"),
    "fresh_focused_axioms_sha256": sha(A / "owned-axioms.json"),
    "actual_fresh_AXIOM_rows_used": 91, "full_main_axiom_audit_claimed": False,
    "old_routes_replayed": len(replayed), "old_route_results": replayed,
    "changed_old_gate_sets": lower_preflight["changed_old_gate_sets"],
    "changed_old_dependency_counts": lower_preflight["old_dependency_count_changes"],
    "old_forbidden_removals": [], "incidence_metadata_routes": len(incidence),
    "fresh_split_owner_AXIOM_contracts_checked": 16, "fresh_lower_data_AXIOM_contracts_checked": 6,
    "geometric_construction_audit": geometry, "kernel_pairing_audit": kernel,
    "negative_cases": negative, "other_function_asts_unchanged": True,
    "scope": "The new kernel audit executes against all69 fresh owned AX rows. All608 prior and45 incidence route metadata contracts are replayed; the16 split bridge owners and six changed lower proofs have fresh AX evidence. Other old rows remain explicitly unaudited in this preflight. The complete main public/owned AX sweep must still run after authorized integration.",
}
(D / "checker-preflight.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": result["status"], "old_routes": len(replayed),
                  "new_routes": kernel["route_count"], "diagnostics": kernel["diagnostic_route_count"],
                  "new_owned": kernel["owned_declaration_count"], "negative_cases": len(negative),
                  "full_main_axiom_audit_claimed": False}, indent=2))
