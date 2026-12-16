"""Check whole-joint raw acceptance separately from semantic assumptions."""
from pathlib import Path
from collections import Counter
import hashlib, json

A = Path(__file__).resolve().parent
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
r = read(A / 'result.json')
assert r['status'] == 'passed' and r['exit_code'] == 0
assert r['bound_files_unchanged'] and r['original_sources_artifacts_unchanged']
assert r['all_imported_primary_artifacts_bound'] and not r['mathlib_or_drk_modules']
assert r['all_import_sidecars_presence_and_hashes_unchanged'] and r['audit2_exports_byte_identical']
for sidecar in read(A / 'import-sidecars.json'):
    p = Path(sidecar['path'])
    assert p.is_file() == sidecar['exists'], p
    if sidecar['exists']:
        assert sha(p) == sidecar['sha256'], p
assert r['inputs_sha256'] == sha(A / 'inputs.json')
for p, h in read(A / 'inputs.json')['files'].items():
    assert sha(Path(p)) == h, p
rows = read(A / 'full-graph.json')
g = {row['name']: row for row in rows}
assert len(g) == len(rows) and all(row['kind'] != 'missing' for row in rows)
edges = {n: set(v['dependencies']) | set(v['type_references']) | set(v['body_references'])
         for n, v in g.items()}
assert all(es <= g.keys() for es in edges.values())
owned = {row['name']: row for row in read(A / 'owned-axioms.json')['rows']}
assert set(owned) == set(read(A / 'compiled-inventory.json'))
modules = set(read(A / 'preparation.json')['modules'])
assert set(owned) == {n for n, row in g.items() if row['module'] in modules}
axioms = {n for n, row in g.items() if row['kind'] == 'axiom'}
assert axioms <= {'propext', 'Quot.sound', 'Classical.choice'}
cache = {}
def closure(n):
    if n not in cache:
        found, todo = set(), [n]
        while todo:
            q = todo.pop()
            if q not in found:
                found.add(q)
                todo.extend(edges[q])
        cache[n] = found
    return cache[n]

for n, row in owned.items():
    assert row['equal']
    assert set(row['builtin_axioms']) == set(row['memoized_axioms']) == axioms & closure(n)
    assert not any(g[q]['module'].startswith(('Mathlib', 'Drk')) for q in closure(n))

P = 'Concise.NativeJointSpecification'
literal = P + 'Literal.certificate'
direct = P + 'StructuralAccepted.accepted'
bridge = P + 'StructuralAccepted.boolean_accepted'
accepted = P + 'Certificate.accepted'
code = P + 'Code.'
spec = {
    direct: ({literal, 'Concise.NativeJointStructuralChecker.check'}, set()),
    bridge: ({direct, 'Concise.NativeJointStructuralChecker.check_eq_boolean'}, None),
    accepted: ({bridge, direct}, None),
    code + 'code_accepted_structural': ({direct, literal, code + 'structuralRawCheck_encode'}, set()),
    code + 'code_accepted': ({accepted, 'Concise.NativeJointBooleanProofCodecs.rawCheck_encode'}, None),
    code + 'code_accepted_original': ({accepted, 'Concise.NativeJointExtendedCodecs.rawCheck_encode',
                                    'Concise.NativeJointBooleanChecker.check_eq_old'}, None),
}
routes = {}
for n, (required, expected_axes) in spec.items():
    c = closure(n)
    assert required <= c, (n, required - c)
    axes = axioms & c
    if expected_axes is not None:
        assert axes == expected_axes, (n, axes)
    routes[n] = {'required_present': sorted(required), 'axioms': sorted(axes), 'dependency_count': len(c)}
for suffix in ['decoded_of_accepted', 'structuralCheckCode_eq_checkCode']:
    n = code + suffix
    assert not {literal, direct, bridge, accepted, code + 'proofCode'} & closure(n), n
assert not any(q.endswith('.accepted') for q in closure(literal))
summary = {'status': 'passed', 'owned_count': len(owned),
    'owned_theorems': sum(row['kind'] == 'theorem' for row in owned.values()),
    'full_graph_nodes': len(g), 'actual_imported_modules': r['actual_imported_modules'],
    'axiom_distribution': dict(Counter(','.join(sorted(row['builtin_axioms'])) or '[]'
                                      for row in owned.values())),
    'direct_raw_and_numeric_acceptance_axioms': [],
    'import_sidecar_present_count': r['import_sidecar_present_count'],
    'import_sidecar_absent_count': r['import_sidecar_absent_count'],
    'all_import_sidecars_presence_and_hashes_unchanged': True,
    'audit2_exports_byte_identical': True,
    'equivalence_transfer_axioms_measured_separately': True,
    'scope': 'Complete literal joint proof accepted by an audited generic checker and exact numeral codes.'
             ' No semantic-model or primitive-foundation discharge is claimed.',
    'audit_result_sha256': sha(A / 'result.json'), 'main_written': False, 'original_written': False}
for name, data in [('routes.json', routes), ('summary.json', summary)]:
    p = A / name
    assert not p.exists()
    p.write_text(json.dumps(data, indent=2) + '\n')
print(json.dumps(summary, indent=2))
