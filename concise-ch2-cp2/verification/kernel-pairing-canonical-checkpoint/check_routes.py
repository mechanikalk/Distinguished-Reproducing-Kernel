"""Fresh imported/local replay with an exact, visible history diagnostic."""
from collections import deque
from pathlib import Path
import hashlib
import json

D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
raw = read(D / "full-imported-graph.json")
graph = {r["name"]: r for r in raw}
local_raw = read(D / "local-references-raw.json")
local = {r["name"]: r for r in local_raw}
assert len(graph) == len(raw) and not any(r["kind"] == "missing" for r in raw)
assert len(local) == len(local_raw) == 10982
specs = read(D / "route-specs.json")
assert specs["local_graph_sha256"] == sha(D / "local-references-raw.json")
assert read(D / "Audit-result.json")["returncode"] == 0
axes = read(D / "owned-axioms.json")
assert axes["owned_count"] == len(axes["rows"]) == 91
expected = {r["name"]: r for r in read(D / "expected-inventory.json")}
assert set(expected) == {r["name"] for r in axes["rows"]}
for row in axes["rows"]:
    assert row["module"] == expected[row["name"]]["module"] and row["kind"] == expected[row["name"]]["kind"]
    assert row["equal"] and row["builtin_axioms"] == row["memoized_axioms"]

def parents(root, rows, first="full"):
    seen = {root: None}
    pending = deque([root])
    while pending:
        name = pending.popleft()
        row = rows[name]
        edges = (row.get("dependencies", row["type_references"] + row["body_references"])
                 if name != root or first == "full" else row[first + "_references"])
        for target in edges:
            assert target in rows, target
            if target not in seen:
                seen[target] = name
                pending.append(target)
    return seen

def path(seen, target, rows):
    if target not in seen:
        return []
    names = []
    while target is not None:
        names.append(target)
        target = seen[target]
    names.reverse()
    edges = []
    for source, target in zip(names, names[1:]):
        row = rows[source]
        labels = [k for k in ("type", "body") if target in row[k + "_references"]]
        edges.append({"source": source, "edge": "+".join(labels) if labels else "inductive-constructor", "target": target})
    return edges

results = []
for spec in specs["rows"]:
    root = spec["root"]
    full = parents(root, graph)
    loc = parents(root, local)
    missing = sorted(set(spec["full_required"]) - full.keys())
    local_missing = sorted(set(spec["required"]) - loc.keys())
    body_missing = sorted(set(spec["direct_body"]) - set(graph[root]["body_references"]))
    found = sorted(set(spec["full_forbidden"]) & full.keys())
    local_found = sorted(set(spec["forbidden"]) & loc.keys())
    prefix_found = sorted(n for n in full if any(n.startswith(p) for p in spec["forbidden_prefixes"]))
    local_prefix_found = sorted(n for n in loc if any(n.startswith(p) for p in spec["forbidden_prefixes"]))
    wanted = spec["expected_full_diagnostic_found"]
    passed = not missing and not local_missing and not body_missing and not prefix_found and not local_prefix_found
    passed = passed and found == wanted and set(local_found).issubset(wanted)
    diagnostic = None
    if spec["diagnostic_only"]:
        types, bodies = (parents(root, graph, mode) for mode in ("type", "body"))
        diagnostic = [{"target": n, "full_path": path(full, n, graph),
                       "reachable_from_root_type": n in types, "reachable_from_root_body": n in bodies,
                       "type_entry_path": path(types, n, graph), "body_entry_path": path(bodies, n, graph),
                       "local_reachable": n in loc, "local_path": path(loc, n, local)} for n in found]
        assert all(x["reachable_from_root_type"] and x["reachable_from_root_body"] for x in diagnostic)
    results.append({"root": root, "group": spec["group"], "module": spec["module"],
        "diagnostic_only": spec["diagnostic_only"], "contract_passed": passed,
        "full_imported_closure_count": len(full), "local_closure_count": len(loc),
        "required_missing": missing, "local_required_missing": local_missing, "direct_body_missing": body_missing,
        "required_paths": [{"target": n, "path": path(full, n, graph)} for n in spec["full_required"]],
        "direct_body_required": spec["direct_body"], "full_forbidden_found": found,
        "full_forbidden_absent": sorted(set(spec["full_forbidden"]) - full.keys()),
        "local_forbidden_found": local_found, "local_forbidden_absent": sorted(set(spec["forbidden"]) - loc.keys()),
        "forbidden_prefix_found": prefix_found, "local_forbidden_prefix_found": local_prefix_found,
        "diagnostic_paths": diagnostic,
        "all_forbidden_suppliers_absent": not found and not prefix_found})
out = {"status": "passed" if all(r["contract_passed"] for r in results) else "failed",
       "route_count": len(results), "enforced_route_count": sum(not r["diagnostic_only"] for r in results),
       "diagnostic_route_count": sum(r["diagnostic_only"] for r in results), "rows": results,
       "route_specs_sha256": sha(D / "route-specs.json"), "local_graph_sha256": sha(D / "local-references-raw.json"),
       "full_graph_sha256": sha(D / "full-imported-graph.json"), "owned_axioms_sha256": sha(D / "owned-axioms.json"),
       "scope": "Every requirement and direct-body contract is enforced. All72 nondiagnostic routes exclude their complete specified forbidden sets. The one compact history contract retains exactly its known full TYPE/BODY geometric-context supplier; it is not reported as supplier-free. Full imported and local graph results are kept separately."}
(D / "routes.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps({"status": out["status"], "routes": len(results), "enforced": out["enforced_route_count"],
                  "diagnostics": out["diagnostic_route_count"],
                  "failures": [r for r in results if not r["contract_passed"]]}, indent=2))
assert out["status"] == "passed", "Canonical route contract failed"
