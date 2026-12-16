"""Read-only executable comparison of the private checker against its frozen baseline."""
from pathlib import Path
import ast
import copy
import hashlib
import json
import types

D = Path(__file__).resolve().parent
R = D.parents[2]
BASE = R / "verification/incidence-validity-baseline/scripts/check_concise.py"
CANDIDATE = D / "check_concise.py"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(BASE) == "6e44e46c7802c45909b4da93ba634ee49bbfbeb29b2c4e09ca60648c698238f1"
assert sha(BASE) == sha(R / "scripts/check_concise.py")
inputs = json.loads((D / "checker-inputs-candidate.json").read_text())
trees = {key: ast.parse(path.read_text()) for key, path in [("old", BASE), ("new", CANDIDATE)]}
functions = {key: {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
             for key, tree in trees.items()}
added = set(functions["new"]) - set(functions["old"])
assert added == {"incidence_validity_specs", "incidence_validity_audit"}
assert not set(functions["old"]) - set(functions["new"])
changed = {name for name in functions["old"]
           if ast.dump(functions["old"][name]) != ast.dump(functions["new"][name])}
assert changed == {"certificate_route_audit", "geometric_construction_audit", "audit"}

# Removing precisely the three inserted blocks and two new functions reconstructs
# every original AST node, including all original route literals and exclusions.
restored = copy.deepcopy(trees["new"])
restored.body = [node for node in restored.body
                 if not (isinstance(node, ast.FunctionDef) and node.name in added)]
removed_counts = {}
for function in restored.body:
    if not isinstance(function, ast.FunctionDef) or function.name not in changed:
        continue
    kept = []
    for node in function.body:
        remove = False
        if function.name == "certificate_route_audit":
            remove = (isinstance(node, ast.Assign) and
                      any(isinstance(t, ast.Name) and t.id == "validity_required_repairs"
                          for t in node.targets)) or (
                isinstance(node, ast.For) and isinstance(node.iter, ast.Call) and
                isinstance(node.iter.func, ast.Attribute) and
                isinstance(node.iter.func.value, ast.Name) and
                node.iter.func.value.id == "validity_required_repairs")
        elif function.name == "geometric_construction_audit":
            remove = (isinstance(node, ast.For) and
                      any(isinstance(n, ast.Name) and n.id == "incidence_validity_specs"
                          for n in ast.walk(node.iter)))
        elif function.name == "audit":
            remove = (isinstance(node, ast.Assign) and
                      isinstance(node.value, ast.Call) and
                      isinstance(node.value.func, ast.Name) and
                      node.value.func.id == "incidence_validity_audit")
        if remove:
            removed_counts[function.name] = removed_counts.get(function.name, 0) + 1
        else:
            kept.append(node)
    function.body = kept
assert removed_counts == {"certificate_route_audit": 2,
                          "geometric_construction_audit": 1, "audit": 1}
assert ast.dump(restored) == ast.dump(trees["old"])

modules = {}
for key, path in [("old", BASE), ("new", CANDIDATE)]:
    module = types.ModuleType("checker_delta_" + key)
    module.__file__ = str(path)
    exec(compile(path.read_text(), str(path), "exec"), module.__dict__)
    modules[key] = module
baseline_rows_path = R / "verification/concise-dependencies-raw.json"
rows = json.loads(baseline_rows_path.read_text())

def capture(key, function_name, sentinel, return_expression):
    fn = copy.deepcopy(functions[key][function_name])
    index = next(i for i, node in enumerate(fn.body)
                 if isinstance(node, ast.Assign) and
                 any(isinstance(t, ast.Name) and t.id == sentinel for t in node.targets))
    fn.body = fn.body[:index] + [ast.Return(ast.parse(return_expression, mode="eval").body)]
    fn.name += "_capture"
    wrapper = ast.fix_missing_locations(ast.Module(body=[fn], type_ignores=[]))
    namespace = dict(modules[key].__dict__)
    exec(compile(wrapper, str(CANDIDATE), "exec"), namespace)
    return namespace[fn.name](rows)

old_certificate = capture("old", "certificate_route_audit", "report", "routes")
new_certificate = capture("new", "certificate_route_audit", "report", "routes")
assert old_certificate.keys() == new_certificate.keys()
certificate_delta = {}
for root, (old_required, old_forbidden) in old_certificate.items():
    required, forbidden = new_certificate[root]
    assert forbidden == old_forbidden, root
    if required != old_required:
        repair = inputs["existing_required_repairs"][root]
        assert old_required == set(repair["old_required"])
        assert old_forbidden == set(repair["old_forbidden"])
        assert old_required - required == set(repair["remove"])
        assert required - old_required == set(repair["add"])
        certificate_delta[root] = {
            "removed_required": sorted(old_required - required),
            "added_required": sorted(required - old_required),
            "forbidden_unchanged": sorted(forbidden)}
assert certificate_delta.keys() == inputs["existing_required_repairs"].keys()
old_geometry, old_geometry_forbidden = capture(
    "old", "geometric_construction_audit", "results", "(routes, forbidden_routes)")
new_geometry, new_geometry_forbidden = capture(
    "new", "geometric_construction_audit", "results", "(routes, forbidden_routes)")
assert all(new_geometry[root] == required for root, required in old_geometry.items())
assert all(new_geometry_forbidden.get(root, set()) == old_geometry_forbidden.get(root, set())
           for root in old_geometry)
bridge_roots = {root for root, config in inputs["specs"].items() if config["group"] == "bridge"}
assert new_geometry.keys() - old_geometry.keys() == bridge_roots
assert len(bridge_roots) == 14
assert not old_geometry.keys() - new_geometry.keys()
for row in json.loads((D.parent / "semantics/concise-preservation/gate-delta-validated.json").read_text())["rows"]:
    config = inputs["specs"][row["root"]]
    assert set(row["old_forbidden"]) <= set(config["forbidden"])
    assert set(row["old_required"]) - set(config["required"]) == set(row["removed_old_requirements"])

result = {
    "status": "passed-exact-bounded-checker-delta",
    "scope": "Static AST reconstruction and evaluated route-table comparison; fresh candidate graph and axiom validation are separate.",
    "baseline_checker_sha256": sha(BASE), "candidate_checker_sha256": sha(CANDIDATE),
    "checker_inputs_sha256": sha(D / "checker-inputs-candidate.json"),
    "baseline_local_graph_sha256": sha(baseline_rows_path),
    "added_functions": sorted(added), "changed_functions": sorted(changed),
    "removed_functions": [], "all_other_module_ast_identical": True,
    "original_ast_exact_after_removing_designated_insertions": True,
    "existing_certificate_route_count": len(old_certificate),
    "certificate_required_repairs": certificate_delta,
    "existing_certificate_forbidden_sets_all_identical": True,
    "existing_geometry_route_count": len(old_geometry),
    "existing_geometry_required_and_forbidden_sets_all_identical": True,
    "added_geometry_routes": sorted(bridge_roots),
    "all23_strengthened_routes_retain_every_original_forbidden": True,
    "all23_strengthened_routes_retain_requirements_except_reviewed4_obsolete_suppliers": True,
}
(D / "bounded-delta.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: v for k, v in result.items() if k not in
                  {"certificate_required_repairs", "added_geometry_routes"}}, indent=2))
