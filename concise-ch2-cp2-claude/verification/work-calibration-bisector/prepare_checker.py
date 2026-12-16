"""Prepare exact new contracts and a narrowly specified completeness route change."""
from pathlib import Path
import ast
import hashlib
import json
import pprint

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = Path(__file__).resolve().parent
B = R / 'verification/calibration-bisector-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())

TEMPLATE = '''
def calibration_bisector_specs(by_name):
    """Local dependency gates; full imported routes are checked in the frozen packages."""
    specs = @@SPECS@@
    for spec in specs.values():
        spec["forbidden_expanded"] = set(spec["forbidden"]) | {
            name for name in by_name
            if any(name.startswith(p) for p in spec["forbidden_prefixes"]) or
               any(p in name for p in spec["forbidden_name_fragments"])}
    return specs


def calibration_bisector_audit(rows, construction, type_boundary):
    """Exact ownership, axiom, statement-type and complete proof-route checks."""
    by_name = {row["name"]: row for row in rows}
    if len(by_name) != len(rows):
        raise AuditError("Duplicate calibration/bisector declaration")
    expected_modules = @@OWNED@@
    owned_reports = {}
    for module, expected in expected_modules.items():
        owned = {row["name"]: row for row in rows if row["module"] == module}
        if owned.keys() != expected.keys():
            raise AuditError(f"Calibration/bisector ownership differs: {module}")
        for name, row in owned.items():
            if (not row["axioms_audited"] or row["kind"] != expected[name]["kind"] or
                    sorted(row["axioms"]) != expected[name]["axioms"]):
                raise AuditError(f"Calibration/bisector declaration differs: {name}")
        owned_reports[module] = {
            "declaration_count": len(owned),
            "theorem_count": sum(row["kind"] == "theorem" for row in owned.values()),
            "axiom_union": sorted({a for row in owned.values() for a in row["axioms"]}),
            "declarations": expected,
        }
    closure_cache = {}
    def closure(root):
        if root in closure_cache:
            return closure_cache[root]
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            if name not in by_name:
                raise AuditError(f"Missing calibration/bisector dependency: {name}")
            reached.add(name)
            pending.extend(by_name[name]["type_references"])
            pending.extend(by_name[name]["body_references"])
        closure_cache[root] = reached
        return reached
    scope_gates = @@GATES@@
    direct = expected_modules["Concise.ConstructiveScopeCompleteness"]
    forbidden = set(scope_gates["forbidden_local"]) | {
        name for name in by_name if any(name.startswith(p) for p in scope_gates["forbidden_prefixes"])}
    unknown = forbidden - by_name.keys()
    if unknown:
        raise AuditError(f"Unresolved direct completeness exclusions: {sorted(unknown)}")
    for name in direct:
        if forbidden & closure(name):
            raise AuditError(f"Inherited implementation in direct completeness: {name}")
    specs = calibration_bisector_specs(by_name)
    counts = Counter(spec["group"] for spec in specs.values())
    if counts != @@COUNTS@@:
        raise AuditError("Calibration/bisector route partition differs")
    selected = {}
    for root, spec in specs.items():
        row = by_name.get(root)
        if row is None or not row["axioms_audited"]:
            raise AuditError(f"Missing audited calibration/bisector endpoint: {root}")
        required, excluded = set(spec["required"]), spec["forbidden_expanded"]
        body = set(spec["direct_body"])
        unknown = ({root} | required | excluded | body) - by_name.keys()
        if unknown:
            raise AuditError(f"Unknown calibration/bisector route names: {sorted(unknown)}")
        reached = closure(root)
        if required - reached or excluded & reached or body - set(row["body_references"]):
            raise AuditError(f"Wrong calibration/bisector route {root}: "
                             f"missing={sorted(required-reached)}, forbidden={sorted(excluded & reached)}, "
                             f"missing_direct={sorted(body-set(row['body_references']))}")
        result = {"local_dependency_count": len(reached),
                  "required_present": sorted(required), "forbidden_absent": sorted(excluded)}
        if spec["group"] in {"frame_calibration", "bisector_readouts", "pairing_maps"}:
            if construction["routes"].get(root) != result:
                raise AuditError(f"Construction route not independently reconciled: {root}")
        selected[root] = dict(result, group=spec["group"], kind=row["kind"], axioms=row["axioms"],
                              direct_body_required_present=sorted(body))
    expected_types = {
        "Concise.ConstructiveScope.complete": [],
        "Concise.ConstructiveCompleteness.traceSupported_complete": ["Classical.choice", "Quot.sound", "propext"],
    }
    type_rows = type_boundary.get("rows", [])
    if type_boundary.get("status") != "passed" or len(type_rows) != len(expected_types):
        raise AuditError("Incomplete fresh completeness statement-type axiom audit")
    if {row["name"] for row in type_rows} != expected_types.keys():
        raise AuditError("Completeness statement-type endpoint inventory differs")
    for row in type_rows:
        if (not row["equal"] or sorted(row["builtin_axioms"]) != expected_types[row["name"]] or
                sorted(row["memoized_axioms"]) != expected_types[row["name"]]):
            raise AuditError(f"Completeness statement type dependencies differ: {row['name']}")
    return {"owned_modules": owned_reports, "routes": selected, "route_counts": dict(counts),
            "direct_completeness_owned_exclusions": {"declarations_checked": len(direct),
                "forbidden_local": sorted(forbidden)},
            "statement_type_audit": type_boundary,
            "scope": "Projective unit incidence derives auxiliary calibration and a linear frame map while retaining fixed O/X/I, recursive validity and scalar/module foundations. Bisector formulas and projective covariance use constructed quadrance/spread and derive linear bijectivity from pairing preservation. Direct completeness retains exactly the original recognized closed fragment and truth inputs; its statement type has an empty declared-axiom closure, while its full proof and the preserved legacy interface retain measured axioms. The actual solution-membership route now uses this direct proof. Full imported dependency gates remain in preserved private audits. No Mathlib removal, scalar reconstruction or whole-geometric internal certification is claimed."}


'''


def replacement(source, node, value):
    lines = source.splitlines(keepends=True)
    start = sum(map(len, lines[:node.lineno - 1])) + node.col_offset
    end = sum(map(len, lines[:node.end_lineno - 1])) + node.end_col_offset
    return start, end, value


def main():
    pins = read(Q / 'checker-inputs.json')
    assert pins['ready'] is True
    baseline = B / 'scripts/check_concise.py'
    assert sha(baseline) == sha(R / 'scripts/check_concise.py') == pins['baseline_checker_sha256']
    for path, expected in pins['files'].items():
        assert sha(Path(path)) == expected, path
    owned, specs, external = {}, {}, {}
    for package in pins['packages']:
        contract = read(Path(package['owned_contract']))
        assert not set(owned) & set(contract)
        owned.update(contract)
        for entry in read(Path(package['routes'])):
            root = entry['root']
            assert root not in specs
            specs[root] = {'group': entry.get('group', package['group']),
                          **{k: sorted(n for n in entry.get(k, []) if n.startswith(('Concise.', 'Drk.')))
                             for k in ['required', 'forbidden', 'direct_body']},
                          **{k: entry.get(k, []) for k in ['forbidden_prefixes', 'forbidden_name_fragments']}}
            external[root] = {k: sorted(n for n in entry.get(k, []) if not n.startswith(('Concise.', 'Drk.')))
                              for k in ['required', 'forbidden']}
    for entry in pins['consumer_routes']:
        root = entry['root']
        assert root not in specs
        specs[root] = {k: v for k, v in entry.items() if k != 'root'}
    assert {k: len(v) for k, v in owned.items()} == pins['expected_owned_counts']
    assert len(owned) == 5
    source = baseline.read_text()
    tree = ast.parse(source)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'structural_solution_specs')
    assignment = next(n for n in fn.body if isinstance(n, ast.Assign) and
                      any(isinstance(t, ast.Name) and t.id == 'specs' for t in n.targets))
    top = assignment.value
    gate = pins['replacement_gate']
    node = next(value for key, value in zip(top.keys, top.values) if ast.literal_eval(key) == gate['root'])
    values = {ast.literal_eval(key): value for key, value in zip(node.keys, node.values)}
    changes = []
    for key in ['required', 'forbidden', 'direct_body']:
        old = ast.literal_eval(values[key])
        assert old == gate['before'][key], key
        changes.append(replacement(source, values[key], pprint.pformat(gate['after'][key], width=100)))
    for start, end, text in sorted(changes, reverse=True):
        source = source[:start] + text + source[end:]
    tree = ast.parse(source)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'geometric_construction_audit')
    node = next(n for n in fn.body if isinstance(n, ast.Assign) and
                any(isinstance(t, ast.Name) and t.id == 'results' for t in n.targets))
    insertion = '''    # Incidence calibration and derived projective bisector transport.
    for endpoint, config in calibration_bisector_specs(by_name).items():
        if config["group"] not in {"frame_calibration", "bisector_readouts", "pairing_maps"}:
            continue
        if endpoint in routes:
            raise AuditError(f"Duplicate calibration/bisector construction route: {endpoint}")
        routes[endpoint] = set(config["required"])
        forbidden_routes[endpoint] = config["forbidden_expanded"]
'''
    lines = source.splitlines(keepends=True)
    source = ''.join(lines[:node.lineno - 1]) + insertion + ''.join(lines[node.lineno - 1:])
    from collections import Counter
    counts = dict(Counter(spec['group'] for spec in specs.values()))
    assert counts == pins['route_counts']
    template = TEMPLATE
    for marker, value in [('SPECS', specs), ('OWNED', owned), ('GATES', read(Path(pins['scope_gates']))), ('COUNTS', counts)]:
        template = template.replace('@@' + marker + '@@', pprint.pformat(value, sort_dicts=True, width=105))
    anchor = 'def geometric_construction_audit(rows):\n'
    assert source.count(anchor) == 1
    source = source.replace(anchor, template + anchor)
    anchor = '    memo_report.unlink(missing_ok=True)\n'
    assert source.count(anchor) == 1
    source = source.replace(anchor, anchor + '    (REPORTS / "concise-completeness-type-axioms.json").unlink(missing_ok=True)\n')
    anchor = '    result["scope_frame_bisector_audit"] = scope_frame_bisector_audit(raw_rows, result["geometric_construction_audit"])\n'
    assert source.count(anchor) == 1
    source = source.replace(anchor, anchor +
        '    result["calibration_bisector_audit"] = calibration_bisector_audit(raw_rows, result["geometric_construction_audit"],\n' +
        '        json.loads((REPORTS / "concise-completeness-type-axioms.json").read_text()))\n')
    ast.parse(source)
    (Q / 'check_concise.py').write_text(source)
    (Q / 'expected-owned-contract.json').write_text(json.dumps(owned, indent=2) + '\n')
    (Q / 'external-route-contracts.json').write_text(json.dumps(external, indent=2) + '\n')
    (Q / 'replacement-gate.json').write_text(json.dumps(gate, indent=2) + '\n')
    print(json.dumps({'checker_sha256': sha(Q / 'check_concise.py'), 'new_owned_declarations': sum(map(len, owned.values())),
                      'new_routes': len(specs), 'route_counts': counts, 'old_gate_changes': [gate['root']]}, indent=2))


if __name__ == '__main__':
    main()
