from pathlib import Path
from collections import Counter
import hashlib, json

D = Path(__file__).resolve().parent
R = D.parents[2]
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
execution = read(D / 'Preservation-result.json')
assert execution['returncode'] == 0
assert read(D / 'PreservationSyntax-result.json')['returncode'] == 0
assert execution['execution_inputs_sha256'] == sha(D / 'execution-inputs.json')
execution_inputs = read(D / 'execution-inputs.json')
assert execution_inputs['source_sha256'] == sha(D / 'Preservation.lean')
assert execution_inputs['syntax_source_sha256'] == sha(D / 'PreservationSyntax.lean')
assert execution_inputs['contracts_sha256'] == sha(D / 'contracts.json')
assert execution_inputs['inputs_sha256'] == sha(D / 'inputs.json')
inputs = read(D / 'inputs.json')
for key in ['old_artifacts', 'new_artifacts', 'old_candidate_sources', 'new_sources']:
    for rel, digest in inputs[key].items():
        assert sha(R / rel) == digest, (key, rel)
contracts = read(D / 'contracts.json')
inventory = read(D / 'inventory.json')
preservation = read(D / 'preservation.json')
axioms = read(D / 'focused-axiom-comparison.json')
for name in ['inventory.json', 'preservation.json', 'focused-axiom-comparison.json']:
    assert (D / name).stat().st_mtime_ns >= (D / 'execution-inputs.json').stat().st_mtime_ns
assert preservation['status'] == axioms['status'] == 'passed'
assert preservation['old_owned_count'] == preservation['new_owned_count'] == 2367
assert inventory['old_owned_count'] == inventory['new_owned_count'] == 2367
rename = contracts['private_rename']
assert len(rename) == 1
assert set(inventory['raw_removed_names']) == set(rename)
assert set(inventory['raw_added_names']) == set(rename.values())
assert not inventory['missing_after_private_rename'] and not inventory['added_after_private_rename']
rows = preservation['rows']
assert len(rows) == 2367 and len({r['old_name'] for r in rows}) == 2367
changed = set(contracts['allowed_changed_bodies'])
transferred = set(contracts['transferred_old_names'])
private_contract = contracts['private_helper_reelaboration']
private_name = private_contract['old_name']
assert len(changed) == 6 and len(transferred) == 11
assert {r['old_name'] for r in rows if r['intentional_proof_replacement']} == changed
assert {r['old_name'] for r in rows if r['intentional_owner_transfer']} == transferred
assert {r['old_name'] for r in rows if r['generic_private_helper_reference_only']} == {contracts['generic_helper_reference_change']}
assert {r['old_name'] for r in rows if r['private_helper_reelaboration']} == {private_name}
for row in rows:
    assert row['passed'] and row['raw_type_equal'] and row['universes_equal'] and row['kind_equal']
    assert row['metadata_equal_after_private_rename'] and row['raw_type_references_equal']
    assert row['new_name'] == rename.get(row['old_name'], row['old_name'])
    if row['old_name'] in transferred:
        assert row['old_owner'] == 'Concise.IncidenceValidity'
        assert row['new_owner'] == 'Concise.IncidenceValidityBase'
    else:
        assert row['old_owner'] == row['new_owner']
    assert row['body_references_equal_after_private_rename'] == (row['old_name'] not in changed | {private_name})
    if row['old_name'] == private_name:
        assert not row['raw_body_equal'] and not row['raw_body_references_equal']
        assert row['normalized_body_equal_before_private_rename'] is None
        assert row['normalized_body_equal_after_private_rename'] is None
        assert not row['body_normalization_evaluated']
        assert row['private_removed_body_references'] == private_contract['removed_body_references']
        assert row['private_added_body_references'] == []
        continue
    assert row['normalized_body_equal_after_private_rename'] == (row['old_name'] not in changed)
    if row['generic_private_helper_reference_only']:
        assert not row['raw_body_equal'] and not row['normalized_body_equal_before_private_rename']
        assert not row['raw_body_references_equal']
    elif row['old_name'] not in changed:
        assert row['normalized_body_equal_before_private_rename']
assert axioms['root_count'] == len(axioms['rows']) == 7
assert {r['name'] for r in axioms['rows']} == changed | {private_name}
for row in axioms['rows']:
    assert row['equal'] and row['old_builtin_axioms'] == row['new_builtin_axioms']
    assert set(row['new_builtin_axioms']) <= {'Classical.choice', 'Quot.sound', 'propext'}
out = {
    'status': 'passed-focused-compiled-preservation',
    'scope': 'All2367 declarations owned by the58 affected module names in the exact private112 baseline and113 candidate. No whole-project axiom sweep or global dependency-absence claim.',
    'compared_owned_declarations': 2367,
    'raw_types_universes_kinds_and_type_references_preserved': True,
    'metadata_preserved_after_one_explicit_private_rename': True,
    'raw_body_equal_count': sum(r['raw_body_equal'] for r in rows),
    'normalized_body_equal_before_private_rename_count': sum(r['normalized_body_equal_before_private_rename'] is True for r in rows),
    'normalized_body_equal_after_private_rename_count': sum(r['normalized_body_equal_after_private_rename'] is True for r in rows),
    'six_intentional_proof_body_changes': sorted(changed),
    'ten_public_owner_transfers': sorted(transferred - set(rename)),
    'one_private_helper_rename_and_owner_transfer': rename,
    'generic_body_helper_reference_only_change': contracts['generic_helper_reference_change'],
    'additional_nonidentical_private_helper_reelaboration': private_contract,
    'other_added_or_removed_declarations': [],
    'seven_builtin_axiom_sets_preserved': axioms['rows'],
    'old_kind_counts': dict(Counter(r['kind'] for r in rows)),
    'remaining_scope': 'Fixed coefficient certificates, scalar/calibration/Lean/Mathlib foundations remain; the separate19-route probe establishes only its listed old-validator absences. Any broader affected-owner AX review and main integration remain separate work.',
    'evidence_sha256': {p.name: sha(p) for p in [D / 'inventory.json', D / 'preservation.json',
        D / 'focused-axiom-comparison.json', D / 'Preservation-result.json', D / 'inputs.json',
        D / 'execution-inputs.json', D / 'contracts.json', D / 'Preservation.lean']},
}
(D / 'review-summary.json').write_text(json.dumps(out, indent=2)+'\n')
print(json.dumps({k: v for k, v in out.items() if k not in ['seven_builtin_axiom_sets_preserved', 'evidence_sha256']}, indent=2))
