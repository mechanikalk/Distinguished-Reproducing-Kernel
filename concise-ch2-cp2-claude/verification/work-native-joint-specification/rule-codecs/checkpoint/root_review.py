"""Independent replay of the concrete rule-codec ownership and route audit."""
from pathlib import Path
import hashlib, json
F = Path(__file__).resolve().parent
D = F / 'audit'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
r = read(D / 'result.json')
assert r['exit_code'] == 0 and r['status'] == 'passed'
for flag in ['bound_files_unchanged', 'original_sources_artifacts_unchanged', 'all_imported_primary_artifacts_bound']:
    assert r[flag]
assert r['inputs_sha256'] == sha(D / 'inputs.json')
pins = read(D / 'inputs.json')['files']
for path, expected in pins.items():
    assert sha(Path(path)) == expected, path
resolved = read(D / 'resolved-import-artifacts.json')
assert not resolved['missing'] and len(resolved['rows']) == 2079
for row in resolved['rows']:
    assert pins[row['artifact']] == row['sha256']
    assert not row['module'].startswith(('Mathlib', 'Drk'))
cohort = read(F / 'source-cohort.json')
for m in cohort['modules']:
    build = F / m['build']
    assert sha(build / 'result.json') == m['build_result_sha256']
    b = read(build / 'result.json')
    assert b['exit_code'] == 0 and b['bound_inputs_unchanged']
    for ext, key in [('.lean', 'source_sha256'), ('.olean', 'artifact_sha256')]:
        assert sha(F / (m['module'] + ext)) == m[key] == b[key]
raw = read(D / 'full-graph.json')
graph = {x['name']: x for x in raw}
owners = read(D / 'owned-axioms.json')['rows']
assert len(graph) == len(raw) == 1435 and len(owners) == 80
assert {x['name'] for x in owners} == set(read(D / 'compiled-inventory.json'))
assert all(x['kind'] != 'missing' for x in raw)
edges = {n: set(x['dependencies']) | set(x['type_references']) | set(x['body_references']) for n, x in graph.items()}
assert all(ds <= graph.keys() for ds in edges.values())
gates = read(D / 'all-owned-route-gates.json')
closures = {}
for x in owners:
    name = x['name']
    seen, todo = set(), [name]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(edges[n])
    assert not {n for n in seen if graph[n]['kind'] == 'axiom'}
    assert x['builtin_axioms'] == x['memoized_axioms'] == [] and x['equal']
    assert not any(graph[n]['module'].startswith(('Mathlib', 'Drk')) for n in seen)
    gate = gates[name]
    assert gate['full_dependency_count'] == len(seen) and gate['context_exceptions'] == []
    assert not seen & set(gate['forbidden_algorithms'])
    assert not any(n.startswith(prefix) for n in seen for prefix in gate['forbidden_prefixes'])
    closures[name] = seen
routes = read(D / 'route-specs.json')
assert len(routes) == 27
for name, route in routes.items():
    assert set(route['required']) <= closures[name]
    assert route['empty_axioms_required']

report = {'status': 'passed', 'reviewer': 'root-independent-source-and-auditor-review',
    'source_cohort_sha256': sha(F / 'source-cohort.json'), 'owned_count': 80,
    'theorem_count': sum(x['kind'] == 'theorem' for x in owners),
    'all_owned_axioms_empty': True, 'full_graph_nodes': 1435, 'selected_routes': 27,
    'actual_imported_modules_rehashed': 2079, 'bound_files_rehashed': len(pins),
    'source_findings': [
        'Scalar codec preserves all six fields: atom terms, equality indices, guard indices, complete equality proof, left term and right term.',
        'All three normalization constructors, eight computation constructors and two finite-sum constructors have exact disjoint encodings and inverse maps.',
        'The combined nesting agrees with CombinedCore and the finite rule union; serialization adds no mathematical acceptance rule.',
        'Twelve tests include arbitrary ill-scoped payload preservation, all four checked rule families, wrong targets, absent premises and malformed encodings.',
        'Every codec roundtrip is universal and kernel-checked; numerical check examples transfer through the exact roundtrip before evaluating the original checker.'],
    'auditor_findings': [
        'Inventory uses actual compiled module ownership, including generated declarations.',
        'Builtin collectAxioms is compared with reverse-reachability axiom propagation for every owner.',
        'Independent closure replay uses the union of direct dependencies, type references and body references, including quotient primitive types.',
        'No Mathlib, Drk, target certificate or source-model supplier is in these closures; codec implementations do not depend on checker algorithms.'],
    'limits': ['The inherited unary numeral payload encoding may be extremely large; no materialization or runtime size claim is made.',
               'Codecs alone prove neither the joint target nor reproductive membership.',
               'Expression fingerprints are structural hashes, not raw-body equality evidence.'],
    'evidence_hashes': {name: sha(D / name) for name in ['Audit.lean', 'check_routes.py', 'inputs.json',
        'result.json', 'full-graph.json', 'owned-axioms.json', 'routes.json', 'summary.json']},
    'review_helper_sha256': sha(Path(__file__))}
out = F / 'root-independent-review.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'review': str(out), 'sha256': sha(out)}))
