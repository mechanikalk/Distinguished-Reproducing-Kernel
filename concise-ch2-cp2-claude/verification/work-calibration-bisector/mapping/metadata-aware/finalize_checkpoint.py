"""Finalize reviewed metadata after the exact fresh main and source audits.

Default is read-only. --apply changes only documentation, stage metadata,
integration links and the reconciliation report; it never changes Lean files,
the manuscript ledger, caches, baseline evidence or frozen proof packages.
"""
import argparse
from copy import deepcopy
from pathlib import Path
import hashlib
from checkpoint_common import R, V, D, B, NEW_PATHS, CHANGED_MODULE, CHANGED_ENDPOINT, CHANGED_TOPS
from checkpoint_common import RECONCILIATION, STANDARD, context, sha, read, dump, need, now, get_field
from documentation import changes as documentation_changes

NOTE_SCOPE = (
    'Five new modules are integrated. Of the105 predecessor proof-module sources, '
    '104 remain byte-identical; ConstructiveCompleteness adds the new legacy-scope import '
    'and changes only the traceSupported_complete proof body. All ten predecessor '
    'owned types/universes/kinds and the other nine bodies are preserved, with all ten '
    'measured axiom sets unchanged. The old public completeness statement now routes '
    'through the exact compatibility theorem to the direct constructed-scope proof. '
    'Earlier source/body/axiom claims remain historical claims about their frozen '
    'artifacts; this linkage does not recast them as claims about a replacement body.')


def successor_note(pins, old_hash, new_hash):
    return {
        'source': CHANGED_MODULE,
        'old_source_sha256': old_hash,
        'source_sha256': new_hash,
        'changed_declaration': CHANGED_ENDPOINT,
        'preservation_evidence': deepcopy(pins['proof_replacement']),
        'scope': NOTE_SCOPE,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    c = context()
    pins, current, report_sha = c['pins'], c['current'], c['report_sha256']
    need(sha(V / 'staged-drafts.json') == pins['pre_finalization_stages_sha256'], 'Stage inputs changed')
    for path, digest in pins['documentation_sha256'].items():
        need(sha(R / path) == digest, 'Documentation changed since review: ' + path)
    baseline_links = c['baseline_manifest']['manifest_current_links']
    need(set(pins['old_manifests']) == {Path(p).name for p in baseline_links}, 'Old manifest pins incomplete')
    for name, item in pins['old_manifests'].items():
        need(sha(V / name) == sha(R / item['path']) == item['sha256'], 'Predecessor manifest changed: ' + name)
    need(set(pins['new_manifests']) == set(NEW_PATHS), 'Wrong new top manifest cohort')
    for name, item in pins['new_manifests'].items():
        need(sha(V / name) == item['top_before_sha256'], 'Unfinalized new top changed: ' + name)
        frozen_path = R / item['frozen_path']
        need(sha(frozen_path) == item['frozen_sha256'], 'Frozen new proof manifest changed: ' + name)
        original, top = read(frozen_path), read(V / name)
        need(all(top.get(k) == v for k, v in original.items()), 'New top changed original proof claims: ' + name)
        extras = set(top) - set(original)
        expected_extras = {'proof_replacement'} if name == 'integration-constructive-scope-completeness.json' else set()
        need(extras == expected_extras, 'Unreviewed extra new top fields: ' + name)
        if expected_extras:
            need(top['proof_replacement'] == pins['proof_replacement'], 'Scope replacement reference differs')
            need(original['replacement_included'] is False, 'Canonical scope package silently included later replacement')
        for rule in item['field_checks']:
            need(get_field(original, rule['keys']) == rule['value'], 'Frozen proof field differs: ' + name)
    changes = {}
    stages = deepcopy(c['stages'])
    pending = [e for e in stages if 'integrated_successor' not in e]
    need({e['path']: e['intended_successor'] for e in pending} == pins['pending_stages'] and len(pending) == 6,
         'Pending stages differ from five new modules and one body replacement')
    old_stages = {e['path']: e for e in c['old_stages']}
    affected_old_stages = []
    for entry in stages:
        previous = entry.get('integrated_successor')
        successor = previous['path'] if previous else entry['intended_successor']
        if previous:
            need(entry == old_stages[entry['path']], 'Old stage changed before finalization')
            if previous['source_sha256'] != current[successor]:
                need(successor == CHANGED_MODULE and previous['source_sha256'] ==
                     c['baseline_report']['source_sha256'][CHANGED_MODULE], 'Unexpected old-stage source change')
                need('calibration_bisector_successor_note' not in entry, 'Replacement stage note already exists')
                entry.setdefault('historical_integrated_successors', []).append(deepcopy(previous))
                entry['calibration_bisector_successor_note'] = successor_note(
                    pins, previous['source_sha256'], current[successor])
                affected_old_stages.append(entry['path'])
        else:
            need((R / entry['verification_manifest']).is_file(), 'Pending stage proof manifest missing')
            entry['historical_check_status'] = entry['status']
            entry['historical_scope'] = entry['scope']
            entry['status'] = 'historical-checked-draft-with-integrated-successor'
            entry['scope'] = ('Historical separately checked draft with a fully audited canonical successor. '
                'Original bytes and direct-check scope are preserved; the draft is not separately imported or counted twice.')
        entry['integrated_successor'] = {
            'path': successor, 'source_sha256': current[successor],
            'verification_status': 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
            'report': 'verification/concise-audit.json', 'report_sha256': report_sha,
        }
        for other in entry.get('additional_integrated_successors', []):
            need(other['source_sha256'] == current[other['path']], 'Unexpected additional stage source change')
    need(set(affected_old_stages) == {'staging/ConstructiveCompletenessDraft.lean',
         'staging/CompletenessChildrenDraft.lean'}, 'Expected two old proof-successor stages differ')
    need(len(stages) == c['application']['stages'] == 90 and all('integrated_successor' in e for e in stages),
         'Stage finalization incomplete')
    changes[V / 'staged-drafts.json'] = dump(stages)
    actual_old = {p.name for p in V.glob('integration-*.json')
                  if isinstance(read(p), dict) and 'main_integration_audit' in read(p)}
    need(actual_old == set(pins['old_manifests']) and len(actual_old) == 36, 'Old top linkage cohort changed')
    linked, changed_tops = [], []
    for name in sorted(set(pins['old_manifests']) | set(NEW_PATHS)):
        path = V / name
        data = read(path)
        previous = data.get('main_integration_audit')
        if previous:
            need('pre_calibration_bisector_manifest' not in data and 'calibration_bisector_checkpoint' not in data,
                 'Finalizer already ran or checkpoint fields conflict')
            paths = list(previous['source_sha256'])
            differences = {p for p, h in previous['source_sha256'].items() if current[p] != h}
            if differences:
                need(name in CHANGED_TOPS and differences == {CHANGED_MODULE}, 'Unexpected linked source replacement')
                data['calibration_bisector_proof_successor'] = successor_note(
                    pins, previous['source_sha256'][CHANGED_MODULE], current[CHANGED_MODULE])
                changed_tops.append(name)
            else:
                need(name not in CHANGED_TOPS, 'Expected completeness link was not replaced')
            data.setdefault('historical_main_integration_audits', []).append(deepcopy(previous))
            data['pre_calibration_bisector_manifest'] = deepcopy(pins['old_manifests'][name])
            data['calibration_bisector_checkpoint'] = {
                'report': 'verification/concise-audit.json', 'report_sha256': report_sha, 'scope': NOTE_SCOPE}
        else:
            paths = NEW_PATHS[name]
            data['historical_direct_check_status'] = data['status']
            data['status'] = 'full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed'
        data['main_integration_audit'] = {
            'status': 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
            'report': 'verification/concise-audit.json', 'report_sha256': report_sha,
            'source_sha256': {p: current[p] for p in paths},
        }
        changes[path] = dump(data)
        linked.append(str(path.relative_to(R)))
    need(len(linked) == 39 and set(changed_tops) == CHANGED_TOPS, 'New links or exact two proof successors differ')
    changes.update(documentation_changes(c))
    summary = {
        'status': 'passed', 'time_utc': now(), 'report_sha256': report_sha,
        'source_sha256': current, 'source_files': len(current), **c['counts'],
        'new_owned_declarations': 152,
        'new_private_main_owned_matches': c['private_owned_matches'],
        'unchanged_previous_source_modules': 104,
        'changed_previous_source_modules': [CHANGED_MODULE],
        'proof_replacement': deepcopy(pins['proof_replacement']),
        'changed_existing_endpoint': CHANGED_ENDPOINT,
        'old_completeness_owned': 10,
        'old_completeness_types_universes_kinds_preserved': 10,
        'old_completeness_bodies_preserved': 9,
        'new_direct_completeness_owned': 93, 'new_legacy_scope_owned': 3,
        'new_completeness_statement_axioms': [], 'new_completeness_full_axioms': sorted(STANDARD),
        'compatibility_statement_axioms': sorted(STANDARD),
        'foundation_modules': len(c['foundation']['module_counts']),
        'foundation_declarations': c['foundation']['declaration_count'],
        'foundation_theorems': c['foundation']['theorem_count'],
        'ledger_whole': c['source_ledger_audit']['whole_assertions_proved'],
        'ledger_components': c['source_ledger_audit']['checked_component_records'],
        'checked_corrections': c['source_ledger_audit']['checked_correction_records'],
        'whole_by_source': c['source_ledger_audit']['whole_assertions_proved_by_source'],
        'staged_total': len(stages), 'staged_integrated': len(stages), 'pending_staged': 0,
        'old_stages_with_new_proof_successor': sorted(affected_old_stages),
        'main_linked_manifests': len(linked), 'linked_manifests': linked,
        'old_manifests_with_new_proof_successor': sorted(changed_tops),
        'original_snapshot_unchanged': c['original_snapshot']['unchanged'],
        'original_snapshot': c['original_snapshot'],
        'original_nonmetadata_unchanged': c['original_snapshot_classification']['non_metadata']['unchanged'],
        'original_snapshot_classification': c['original_snapshot_classification'],
        'original_metadata_changes': c['original_snapshot_classification']['metadata']['changed'],
        'snapshot_metadata_adjustment': deepcopy(pins['snapshot_metadata_adjustment']),
        'copied_Drk_unchanged': True,
        'preserved_artifacts_checked': c['preserved_artifacts_checked'],
        'source_ledger_report_sha256': sha(V / 'source-ledger-audit.json'),
        'foundation_report_sha256': sha(V / 'foundation-core-audit.json'),
        'type_boundary_sha256': sha(V / 'concise-completeness-type-axioms.json'),
        'finalizer_sha256': sha(Path(__file__)), 'common_guards_sha256': sha(D / 'checkpoint_common.py'),
        'documentation_helper_sha256': sha(D / 'documentation.py'),
        'snapshot_helper_sha256': sha(D / 'metadata_snapshot.py'),
        'metadata_aware_review': deepcopy(pins['metadata_aware_review']),
        'input_pins_sha256': sha(D / 'checkpoint-inputs.json'),
        'documentation_sha256': {name: hashlib.sha256(changes[R / name].encode()).hexdigest()
                                 for name in pins['documentation_sha256']},
        'goal_status': 'active',
        'scope': ('The two exact bisector assertions are source-facing proved and remain internally not-certified. '
            'Projective unit calibration and arbitrary pairing-preserving covariance remove their specified map/calibration premises. '
            'The direct recognized-fragment completeness proof is used by existing solution-membership consumers through '
            'an exact compatibility theorem. Its own statement has no declared-axiom dependency; its full proof and '
            'legacy input statement retain the measured standard three. Original scope, truth premise, all binder guards '
            'and unrestricted supported bounded rows remain. No scalar reconstruction, removal of Mathlib, all-language '
            'completeness, primitive uniqueness or whole-geometric internal certification is claimed.'),
    }
    changes[R / RECONCILIATION] = dump(summary)
    allowed = {V / 'staged-drafts.json', R / RECONCILIATION,
        *(R / p for p in pins['documentation_sha256']),
        *(V / p for p in set(pins['old_manifests']) | set(NEW_PATHS))}
    need(set(changes) == allowed, 'Unexpected finalizer output')
    if args.apply:
        for path, text in changes.items():
            path.write_text(text)
    print(dump({'applied': args.apply, 'files': len(changes),
        'paths': [str(p.relative_to(R)) for p in sorted(changes)], 'summary': summary}))


if __name__ == '__main__':
    main()
