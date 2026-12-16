"""Compare the independent fresh candidate evidence with the frozen main baseline.

Read-only outside this auditor's durable directory. Does not promote any proof.
"""
from pathlib import Path
import hashlib
import json
from collections import Counter

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q = R / 'verification/work-construction-validity'
D = Q / 'concise-audit'
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

result = read(D / 'Audit-result.json')
assert result['returncode'] == 0
inputs = read(D / 'run-inputs.json')
assert result['inputs_sha256'] == sha(D / 'run-inputs.json')
for fresh_name in ['compiled-inventory.json', 'local-references-raw.json',
                   'all-owned-names.json', 'imported-modules.json',
                   'owned-axioms.json', 'routes.json']:
    assert (D / fresh_name).stat().st_mtime_ns >= (D / 'run-inputs.json').stat().st_mtime_ns, fresh_name
for collection in ['sources', 'artifacts', 'all_candidate_artifacts', 'baseline_sources']:
    for rel, digest in inputs['candidate'][collection].items():
        assert sha(R / rel) == digest, (collection, rel)
for rel, digest in inputs['private_umbrella'].items():
    assert sha(R / rel) == digest, rel
assert sha(D / 'Audit.lean') == inputs['audit_source_sha256']
assert sha(D / 'route-specs.json') == inputs['route_specs_sha256']
assert sha(R / 'verification/concise-audit.json') == inputs['candidate']['baseline_main_report_sha256']

old_path = R / 'verification/concise-dependencies-raw.json'
old = {r['name']: r for r in read(old_path)}
new = {r['name']: r for r in read(D / 'local-references-raw.json')}
assert len(old) == 10898 and len(new) == 10913
retired = {'Concise.PowerCertificateSemantics.power_valid_of_formula._simp_1_4'}
assert set(old) - set(new) == retired
bridge = {n for n, r in new.items() if r['module'] == 'Concise.IncidenceValidity'}
assert len(bridge) == 16 and set(new) - set(old) == bridge
changed_bodies = {
    'Concise.IncidenceSolution.carried_coordinates_of_formulas',
    'Concise.SignedIncidenceSolution.carried_coordinates_of_formulas',
    'Concise.FieldIncidenceSolution.carried_reciprocal_of_formula',
    'Concise.FieldIncidenceSolution.carried_division_of_formula',
    'Concise.PowerCertificateSemantics.power_valid_of_formula',
}
actual_changed_refs = set()
for name in set(old) & set(new):
    a, b = old[name], new[name]
    for field in ['module', 'kind', 'body_available']:
        assert a[field] == b[field], (name, field)
    assert set(a['type_references']) == set(b['type_references']), name
    if set(a['body_references']) != set(b['body_references']):
        actual_changed_refs.add(name)
assert actual_changed_refs == changed_bodies, actual_changed_refs
unresolved = sorted({n for row in new.values() for n in
                     row['type_references'] + row['body_references'] if n not in new})
incoming_retired = sorted(row['name'] for row in new.values() if retired.intersection(
    row['type_references'] + row['body_references']))
assert not unresolved and not incoming_retired

axioms = read(D / 'owned-axioms.json')
assert axioms['status'] == 'passed' and axioms['owned_count'] == 269
owned = {r['name']: r for r in axioms['rows']}
assert len(owned) == 269 and bridge <= set(owned)
standard = ['Classical.choice', 'Quot.sound', 'propext']
survivors = []
for name, row in owned.items():
    assert row['builtin_axioms'] == row['memoized_axioms'] and row['equal']
    assert set(row['builtin_axioms']) <= set(standard)
    if name in bridge:
        assert sorted(row['builtin_axioms']) == standard
        assert row['kind'] == 'theorem' and not row['old_validity_suppliers_reached']
    else:
        baseline = old[name]
        assert baseline['axioms_audited']
        assert sorted(row['builtin_axioms']) == sorted(baseline['axioms']), name
        assert row['module'] == baseline['module'] and row['kind'] == baseline['kind']
        survivors.append({'name': name, 'axioms': sorted(row['builtin_axioms']),
                          'exact_axiom_set_preserved': True})
assert len(survivors) == 253
preservation_path = Q / 'semantics/concise-preservation/preservation.json'
preservation = read(preservation_path)
assert preservation['old_owned_count'] == 254 and preservation['new_owned_count'] == 253
surviving_preservation_rows = [r for r in preservation['rows'] if not r['missing_from_new_environment']]
assert len(surviving_preservation_rows) == 253
assert {r['name'] for r in surviving_preservation_rows} == set(owned) - bridge
assert set(preservation['retired_from_owned']) == retired
for row in surviving_preservation_rows:
    assert row['raw_type_equal'] and row['universes_equal'] and row['kind_equal']
    assert row['metadata_equal'] and row['type_references_equal']
    assert row['old_owner'] == row['new_owner'] == owned[row['name']]['module']
    assert row['intentional_body_change'] == (row['name'] in changed_bodies)
    assert row['normalized_body_equal'] == (row['name'] not in changed_bodies)
    assert row['body_references_equal'] == (row['name'] not in changed_bodies)

routes = read(D / 'routes.json')
assert routes['status'] == 'passed' and routes['route_count'] == 73
assert routes['enforced_route_count'] == 66 and routes['diagnostic_route_count'] == 7
for row in routes['rows']:
    assert not row['required_missing']
    if not row['diagnostic_only']:
        assert not row['forbidden_found'] and row['all_listed_suppliers_absent']
proposal_path = Q / 'semantics/concise-preservation/gate-delta-validated.json'
proposal = read(proposal_path)
specs = read(D / 'route-specs.json')
assert specs['proposal_sha256'] == sha(proposal_path)
gate_specs = [r for r in specs['routes'] if r['group'] == 'preserved-main-gate']
assert len(gate_specs) == len(proposal['rows']) == 23
for a, b in zip(gate_specs, proposal['rows']):
    assert a['root'] == b['root'] and a['old_path'] == b['path']
    assert set(a['required']) == set(b['proposed_required'])
    assert set(a['forbidden']) == set(b['proposed_forbidden'])
    assert set(b['old_forbidden']) <= set(a['forbidden'])

out = {
    'status': 'passed-independent-candidate-comparison',
    'scope': 'Private compiled candidate only; exact AX sets and local reference changes. Full raw type/body preservation is separate pinned compiled evidence, not inferred from references.',
    'baseline_local_rows': len(old), 'candidate_local_rows': len(new),
    'candidate_concise_owned_count': len(read(D / 'all-owned-names.json')),
    'compared_surviving_old_owned_axiom_sets': 253,
    'new_owned_theorems': 16, 'new_axiom_set': standard,
    'exact_old_axiom_sets_preserved': True,
    'retired': sorted(retired), 'retired_incoming_references': incoming_retired,
    'unresolved_local_references': unresolved,
    'changed_old_direct_body_reference_rows': sorted(actual_changed_refs),
    'all_other_old_local_reference_rows_preserved': True,
    'kind_counts': dict(Counter(r['kind'] for r in owned.values())),
    'surviving_old_owned_rows': survivors,
    'conditional_transport_scope': '18 frame transport roots retain their existing Valid premise; no claim that these conditional theorem bodies themselves use the new validity bridge.',
    'data_wrapper_scope': 'Two old power data gates preserve their old forbiddens and new reciprocal/division exclusions, but four additional arithmetic-validator bans are impossible for their unchanged types. All seven diagnostic wrappers retain a fixed multiplication certificate; six retain the four old arithmetic validators. These residual data foundations are recorded, not declared eliminated.',
    'evidence_sha256': {str(p.relative_to(R)): sha(p) for p in [
        old_path, preservation_path, proposal_path,
        D / 'Audit.lean', D / 'Audit-result.json', D / 'run-inputs.json',
        D / 'owned-axioms.json', D / 'routes.json', D / 'route-specs.json',
        D / 'local-references-raw.json', D / 'wrapper-local-paths.json']},
}
(D / 'independent-comparison.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({k: v for k, v in out.items() if k not in ['surviving_old_owned_rows', 'evidence_sha256']}, indent=2))
