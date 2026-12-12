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
modules = {'NativeJointIncidenceHalving', 'NativeJointIncidenceHalvingMeaning'}
assert set(owned) == set(read(A / 'compiled-inventory.json')) == {n for n, r in g.items() if r['module'] in modules}
assert len(owned) == 28 and sum(r['kind'] == 'theorem' for r in owned.values()) == 22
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
    assert not any(g[q]['module'].startswith(('NativeJointSpecificationCertificate', 'NativeJointSpecificationMeaning', 'NativeJointCompositional', 'NativeJointHalving')) for q in c)
routes = read(A / 'routes.json')
assert len(routes) == 16
for n, route in routes.items():
    c = closures[n]
    assert set(route['required_present']) <= c
    assert set(route['axioms']) == axioms & c
    assert set(route['permitted_old_drk_theorems']) == old & c
    assert route['dependency_count'] == len(c)
P = 'Concise.NativeJointIncidenceHalving.'
M = 'Concise.NativeJointIncidenceHalvingMeaning.'
assert 'Concise.ProjectiveReciprocal.divisionConstruction' in closures[P + 'halve']
assert 'Concise.CarriedInterpretation.representativeDivision_valid' in closures[P + 'halveRepresentative_valid']
assert P + 'two_ne_zero' in closures[P + 'halve']
assert 'Concise.NativeJointActualOperatorNonfield.actual_two_has_no_inverse' in closures[M + 'incidence_halving_not_generated']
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
    'verified': {'inputs_rehashed': len(inputs['files']), 'actual_imports_resolved': len(imports), 'available_import_sources_rehashed': sum('source' in row for row in imports), 'toolchain_module_without_source_binding': ['Lake.Util.Casing'], 'owners': len(owned), 'theorems': 22, 'graph_nodes': len(g), 'union_edges': sum(map(len, edges.values())), 'routes': len(routes), 'permitted_source_support_theorems': sorted(allowed)},
    'source_findings': [
        'The denominator is actual carried incidence addition of the constructed unit to itself. It is not a newly assumed scalar.',
        'The halving representative is definitionally the existing literal join/meet division construction. A separate validity theorem covers every intermediate construction on this admitted domain.',
        'Denominator nonzeroness is proved through the existing complex readout and complex two_ne_zero. This retains characteristic and geometric comparison foundations.',
        'The exact carried construction is transported onto the original lifted-complex companion point space by ofComplex and readout. Its equality to ambient coordinate halving proves additivity, doubling and commutation with the exact phase-one companion.',
        'The previously proved lattice obstruction proves that no member of the old generated operator ring acts as this incidence halving map. This is a genuine operation beyond that ring, not a proof of an entire reconstructed field.',
        'All declarations retain the measured standard three axioms and admitted-state/calibrated-frame prerequisites. No closed native halving certificate, primitive existence, or foundation elimination is asserted.'
    ],
    'reviewed_files': {str(p): sha(p) for p in files},
}
out = D / 'reviews/root-independent-review.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'review': str(out), 'sha256': sha(out), 'verified': report['verified']}))
