"""Independent graph traversal for operator existence and its exact meaning."""
from pathlib import Path
from collections import Counter
import hashlib, json
A = Path(__file__).resolve().parent
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
r = read(A / 'result.json')
assert r['status'] == 'passed' and r['exit_code'] == 0
assert r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound']
assert r['all_import_sidecars_presence_and_hashes_unchanged']
assert r['inputs_sha256'] == sha(A / 'inputs.json')
for p, h in read(A / 'inputs.json')['files'].items():
    assert sha(Path(p)) == h, p
for row in read(A / 'import-sidecars.json'):
    p = Path(row['path'])
    assert p.is_file() == row['exists']
    if row['exists']:
        assert sha(p) == row['sha256']
rows = read(A / 'full-graph.json')
g = {row['name']: row for row in rows}
assert len(g) == len(rows) and all(v['kind'] != 'missing' for v in g.values())
edges = {n: set(v['dependencies']) | set(v['type_references']) | set(v['body_references'])
         for n, v in g.items()}
assert all(es <= g.keys() for es in edges.values())
owned = {row['name']: row for row in read(A / 'owned-axioms.json')['rows']}
modules = {'NativeJointOperatorCertificate', 'NativeJointOperatorMeaning'}
assert set(owned) == set(read(A / 'compiled-inventory.json')) == {
    n for n, v in g.items() if v['module'] in modules}
axioms = {n for n, v in g.items() if v['kind'] == 'axiom'}
assert axioms <= {'propext', 'Quot.sound', 'Classical.choice'}
cache = {}
def closure(n):
    if n not in cache:
        found, pending = set(), [n]
        while pending:
            v = pending.pop()
            if v not in found:
                found.add(v)
                pending.extend(edges[v])
        cache[n] = found
    return cache[n]
raw = 'Concise.NativeJointOperatorCertificate.'
meaning = 'Concise.NativeJointOperatorMeaning.'
for n, row in owned.items():
    assert row['equal']
    assert set(row['builtin_axioms']) == set(row['memoized_axioms']) == axioms & closure(n)
    assert not any(g[q]['module'].startswith('Drk') for q in closure(n)), n
    if row['module'] == 'NativeJointOperatorCertificate':
        assert not row['builtin_axioms'], n
        assert not any(g[q]['module'].startswith('Mathlib') for q in closure(n)), n
    assert not any(g[q]['module'].startswith('NativeJointSpecification') for q in closure(n)), n
required = {
    raw + 'certificate': {raw + 'witness', raw + 'squareCoordinate', raw + 'addCoordinate',
        'Concise.NativeJointQuarterTurnCertificate.reflectNormalized'},
    raw + 'accepted': {raw + 'certificate', raw + 'sentence', 'Concise.NativeJointCombinedCore.check'},
    meaning + 'sentence_meaning': {raw + 'sentence', meaning + 'Full'},
    meaning + 'exists_of_accepted': {meaning + 'sentence_meaning',
        'Concise.NativeJointExtensible.check_sound', 'Concise.NativeJointAdjointCertificateMeaning.rules_sound'},
    meaning + 'exists_operator': {meaning + 'exists_of_accepted', raw + 'accepted', raw + 'certificate'},
}
routes = {}
for n, wanted in required.items():
    assert wanted <= closure(n), (n, wanted - closure(n))
    routes[n] = {'required_present': sorted(wanted), 'axioms': sorted(axioms & closure(n)),
                 'dependency_count': len(closure(n))}
for n in [meaning + 'exists_of_accepted', meaning + 'sentence_meaning']:
    assert not {raw + 'certificate', raw + 'accepted'} & closure(n), n
for n in owned:
    assert not {'Concise.NativeJointQuarterTurnCertificate.accepted',
                'Concise.NativeJointQuarterTurnCertificate.add_accepted',
                'Concise.NativeJointCompanionCertificate.accepted'} & closure(n), n
summary = {'status': 'passed', 'owned_count': len(owned),
    'owned_theorems': sum(v['kind'] == 'theorem' for v in owned.values()),
    'all_raw_owners_axiom_free': True, 'arbitrary_boundary_fixed_independent': True,
    'graph_nodes': len(g), 'complete_union_edges': sum(map(len, edges.values())),
    'actual_imported_modules': r['actual_imported_modules'],
    'actual_import_sidecar_present_count': r['actual_import_sidecar_present_count'],
    'actual_import_sidecar_absent_count': r['actual_import_sidecar_absent_count'],
    'axiom_distribution': dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in owned.values())),
    'selected_routes': len(routes), 'audit_result_sha256': sha(A / 'result.json'),
    'scope': 'Closed current-calculus certificate for existence of an additive point operator with square equal to point negation. Witness is the existing companion at phase one; only generic scalar reflection, normalization and ordinary logical rules used.',
    'limits': ['Operator carrier is Point -> Point, not the original scalar sort.',
        'Semantic truth retains ComplexInterpretation and existing point addition/negation.',
        'No scalar-field inversion, conjugation, completeness or primitive-datum derivation proved.'],
    'original_written': False, 'main_written': False}
for name, value in [('routes.json', routes), ('summary.json', summary)]:
    p = A / name
    assert not p.exists()
    p.write_text(json.dumps(value, indent=2) + '\n')
print(json.dumps(summary, indent=2))
