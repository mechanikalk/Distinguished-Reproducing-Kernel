from pathlib import Path
import hashlib, json

D = Path(__file__).resolve().parents[1]
A = D / 'audit'
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
inputs = read(A / 'inputs.json')
result = read(A / 'result.json')
assert result['status'] == 'passed' and result['exit_code'] == 0
assert result['all_bound_files_unchanged'] and result['sidecar_hashes_and_absences_unchanged'] and result['import_sets_equal']
assert sha(A / 'inputs.json') == result['inputs_sha256']
for p, h in inputs['files'].items():
    assert sha(Path(p)) == h, p
imports = read(A / 'resolved-imports.json')
roots = [Path(p) for p in inputs['LEAN_PATH'].split(':')]
assert {r['module'] for r in imports} == set(read(A / 'imported-modules.json')) == set(read(A / 'probe-imports.json'))
for row in imports:
    rel = Path(*row['module'].split('.')).with_suffix('.olean')
    resolved = next(p / rel for p in roots if (p / rel).is_file())
    assert resolved.resolve() == Path(row['artifact']).resolve(), row['module']
    assert sha(resolved) == row['sha256']
    if 'source' in row:
        assert sha(Path(row['source'])) == row['source_sha256']
    else:
        assert row['module'] == 'Lake.Util.Casing'
sidecars = read(A / 'import-sidecars.json')
assert len(sidecars) == 4 * len(imports)
for row in sidecars:
    p = Path(row['path'])
    assert p.is_file() == row['exists'], p
    if row['exists']:
        assert sha(p) == row['sha256'], p
rows = read(A / 'full-graph.json')
g = {r['name']: r for r in rows}
assert len(g) == len(rows) and all(r['kind'] != 'missing' for r in rows)
edges = {n: set(r['dependencies']) | set(r['type_references']) | set(r['body_references']) for n, r in g.items()}
assert all(e == set(g[n]['dependencies']) and e <= g.keys() for n, e in edges.items())
owned = {r['name']: r for r in read(A / 'owned-axioms.json')['rows']}
modules = {'NativeJointHalvingUniquenessCore', 'NativeJointIncidenceHalvingUniqueness'}
assert set(owned) == set(read(A / 'compiled-inventory.json')) == {n for n, r in g.items() if r['module'] in modules}
assert len(owned) == 13 and sum(r['kind'] == 'theorem' for r in owned.values()) == 13
axioms = {n for n, r in g.items() if r['kind'] == 'axiom'}
assert axioms == {'Classical.choice', 'Quot.sound', 'propext'}
old = {r['name'] for r in read(A / 'imported-drk-theorem-inventory.json')}
allowed = {
    'Drk.FPL.CarriedAnchorFrame.companion._proof_1',
    'Drk.FPL.CarriedAnchorFrame.companion_normSq',
    'Drk.FPL.CarriedAnchorFrame.companion_orthogonal',
    'Drk.FPL.CarriedAnchorFrame.frame_unitary',
    'Drk.FPL.CompactHomogeneousReturn.lift._proof_1',
    'Drk.FPL.CompactHomogeneousReturn.lift_inverse',
    'Drk.FPL.CompactHomogeneousReturn.lift_smul',
    'Drk.FPL.CompactHomogeneousReturn.toCarrier._proof_1',
    '_private.Drk.Papers.NoFreeParameters.CarriedAnchorFrame.0.Drk.FPL.CarriedAnchorFrame.coordinate_unit',
    '_private.Drk.Papers.NoFreeParameters.CompactHomogeneousReturn.0.Drk.FPL.CompactHomogeneousReturn.lift_tail',
}
assert old & g.keys() == allowed
def closure(n):
    seen, pending = set(), [n]
    while pending:
        x = pending.pop()
        if x not in seen:
            seen.add(x)
            pending.extend(edges[x])
    return seen
closures = {n: closure(n) for n in owned}
for n, row in owned.items():
    c = closures[n]
    assert row['equal'] and axioms & c == set(row['builtin_axioms']) == set(row['memoized_axioms'])
    assert old & c <= allowed
    assert not any(g[q]['module'].startswith(('NativeJointSpecificationCertificate', 'NativeJointSpecificationMeaning', 'NativeJointCompositional', 'NativeJointHalvingGuardDiagnostic')) for q in c)
routes = read(A / 'routes.json')
assert len(routes) == 12
for n, route in routes.items():
    c = closures[n]
    assert set(route['required_present']) <= c
    assert set(route['axioms']) == axioms & c
    assert set(route['permitted_old_drk_theorems']) == old & c
    assert route['dependency_count'] == len(c)
for n, row in owned.items():
    if row['module'] == 'NativeJointHalvingUniquenessCore':
        assert not axioms & closures[n]
        assert all(not g[q]['module'].startswith(('Mathlib', 'Drk')) for q in closures[n])
    assert 'Concise.NativeJointIncidenceHalvingMeaning.halving_commutes_actual_turn' not in closures[n]
    assert 'Concise.NativeJointIncidenceHalvingMeaning.halving_commutes_exact_companion' not in closures[n]
assert 'Concise.NativeJointHalvingUniquenessCore.commutes_quarterTurn' in closures['Concise.NativeJointIncidenceHalvingUniqueness.incidence_halving_commutes_companion']
cohort = read(D / 'source-cohort.json')
for module, row in cohort['modules'].items():
    assert sha(D / (module + '.lean')) == row['source_sha256']
    assert sha(D / (module + '.olean')) == row['artifact_sha256']
    B = D / row['build']
    r = read(B / 'result.json')
    assert r['exit_code'] == 0 and r['bound_inputs_unchanged']
    assert sha(B / 'source.lean') == row['source_sha256']
    assert sha(B / 'inputs.json') == r['inputs_sha256']
    assert sha(B / 'result.json') == row['build_result_sha256']
files = [A / f for f in ['result.json', 'inputs.json', 'summary.json', 'routes.json', 'check_routes.py', 'full-graph.json', 'owned-axioms.json', 'import-sidecars.json', 'resolved-imports.json', 'Audit.lean', 'run.py']]
files += [D / 'source-cohort.json', Path(__file__).resolve()]
for module, row in cohort['modules'].items():
    files += [D / (module + '.lean'), D / (module + '.olean'), D / row['build'] / 'inputs.json', D / row['build'] / 'result.json']
report = {
    'status': 'independent-audit-review-passed', 'reviewer': '/root', 'unresolved': [],
    'verified': {'inputs_rehashed': len(inputs['files']), 'actual_imports_resolved': len(imports), 'available_import_sources_rehashed': sum('source' in row for row in imports), 'toolchain_module_without_source_binding': ['Lake.Util.Casing'], 'owners': len(owned), 'theorems': 13, 'graph_nodes': len(g), 'union_edges': sum(map(len, edges.values())), 'routes': len(routes), 'permitted_source_support_theorems': sorted(allowed)},
    'source_findings': [
        'Additivity of H and doubling-after-H identity give H-after-doubling identity. Applying H to equality of doubled points proves doubling injective.',
        'Any right inverse of doubling agrees pointwise with H; the competitor requires no additivity premise. Its additivity then follows from equality to H.',
        'Every additive point map commutes with H by applying doubling injectivity. Quarter-turn commutation is a specialization, without any geometric coordinate-commutation theorem supplier.',
        'The incidence bridge supplies existence from the already literal join/meet halving and its proved additivity and doubling identities. No additional existence hypothesis is introduced.',
        'Two admitted calibrations induce the same halving operation on the shared actual point space. Neither the admitted states nor complete datum realizations are asserted equal.',
        'The six generic theorem closures are empty. The seven actual-incidence theorems retain standard-three axioms and calibrated complex/source support premises.'
    ],
    'reviewed_files': {str(p): sha(p) for p in files},
}
out = D / 'reviews/root-independent-review.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'review': str(out), 'sha256': sha(out), 'verified': report['verified']}))
