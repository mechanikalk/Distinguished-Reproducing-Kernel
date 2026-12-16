"""Read-only final consistency check; --apply writes only its freshness report."""
import argparse
from copy import deepcopy
from pathlib import Path
from checkpoint_common import R, V, D, NEW_PATHS, CHANGED_MODULE, CHANGED_TOPS
from checkpoint_common import RECONCILIATION, FRESHNESS, context, sha, read, dump, need, now


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    c = context()
    pins, current, report_sha = c['pins'], c['current'], c['report_sha256']
    rec = read(R / RECONCILIATION)
    need(rec['status'] == 'passed' and rec['goal_status'] == 'active', 'Reconciliation status invalid')
    need(rec['report_sha256'] == report_sha and rec['source_sha256'] == current, 'Reconciliation source/report stale')
    need(all(rec[k] == v for k, v in c['counts'].items()), 'Reconciliation dynamic counts differ')
    need(rec['original_snapshot'] == c['original_snapshot'] and
         rec['original_snapshot_unchanged'] == c['original_snapshot']['unchanged'] and
         rec['original_nonmetadata_unchanged'] is True and
         rec['original_snapshot_classification'] == c['original_snapshot_classification'] and
         rec['original_metadata_changes'] == c['original_snapshot_classification']['metadata']['changed'] and
         rec['snapshot_metadata_adjustment'] == pins['snapshot_metadata_adjustment'] and
         rec['metadata_aware_review'] == pins['metadata_aware_review'],
         'Original raw snapshot or visible metadata classification differs')
    need((rec['source_files'], rec['staged_total'], rec['staged_integrated'], rec['pending_staged'],
          rec['main_linked_manifests'], rec['ledger_whole'], rec['ledger_components'], rec['checked_corrections']) ==
         (111, 90, 90, 0, 39, 35, 136, 3), 'Reconciliation scope differs')
    for key, path in [('source_ledger_report_sha256', V / 'source-ledger-audit.json'),
                      ('foundation_report_sha256', V / 'foundation-core-audit.json'),
                      ('type_boundary_sha256', V / 'concise-completeness-type-axioms.json'),
                      ('finalizer_sha256', D / 'finalize_checkpoint.py'),
                      ('common_guards_sha256', D / 'checkpoint_common.py'),
                      ('documentation_helper_sha256', D / 'documentation.py'),
                      ('snapshot_helper_sha256', D / 'metadata_snapshot.py'),
                      ('input_pins_sha256', D / 'checkpoint-inputs.json')]:
        need(rec[key] == sha(path), 'Reconciliation evidence/helper changed: ' + key)
    need(set(rec['documentation_sha256']) == set(pins['documentation_sha256']) == {
        'README.md', 'docs/foundations-audit.md', 'docs/concise-obligations.md',
        'docs/compact-dual-source-ledger.md', 'docs/next-algebraic-mappings.md'}, 'Wrong documentation cohort')
    for path, digest in rec['documentation_sha256'].items():
        need(sha(R / path) == digest, 'Final documentation changed: ' + path)
    stages = c['stages']
    old_stages = {e['path']: e for e in c['old_stages']}
    all_stages = {e['path']: e for e in stages}
    need(set(all_stages) == set(old_stages) | set(pins['pending_stages']), 'Final stage names differ')
    changed_stage_sources = set()
    for entry in stages:
        link = entry['integrated_successor']
        need(link['report_sha256'] == report_sha and link['source_sha256'] == current[link['path']], 'Stale stage successor')
        if entry['path'] in old_stages:
            previous = old_stages[entry['path']]
            restored = deepcopy(entry)
            restored['integrated_successor'] = deepcopy(previous['integrated_successor'])
            if previous['integrated_successor']['source_sha256'] != link['source_sha256']:
                need(link['path'] == CHANGED_MODULE, 'Unexpected old-stage source changed')
                need(restored['historical_integrated_successors'] ==
                     previous.get('historical_integrated_successors', []) + [previous['integrated_successor']],
                     'Proof stage history not append-only')
                note = restored.pop('calibration_bisector_successor_note')
                need(note['preservation_evidence'] == pins['proof_replacement'] and
                     note['old_source_sha256'] == previous['integrated_successor']['source_sha256'] and
                     note['source_sha256'] == current[CHANGED_MODULE], 'Proof-stage successor evidence differs')
                if 'historical_integrated_successors' in previous:
                    restored['historical_integrated_successors'] = deepcopy(previous['historical_integrated_successors'])
                else:
                    restored.pop('historical_integrated_successors')
                changed_stage_sources.add(entry['path'])
            need(restored == previous, 'Old stage metadata changed outside current linkage/proof-successor history')
        else:
            need(link['path'] == pins['pending_stages'][entry['path']] and
                 entry['status'] == 'historical-checked-draft-with-integrated-successor' and
                 'historical_check_status' in entry and 'historical_scope' in entry,
                 'New stage lost original checked scope/status')
    need(changed_stage_sources == set(rec['old_stages_with_new_proof_successor']) == {
        'staging/ConstructiveCompletenessDraft.lean', 'staging/CompletenessChildrenDraft.lean'},
         'Old proof-successor stage set differs')
    actual = {p.name: read(p) for p in V.glob('integration-*.json')
              if isinstance(read(p), dict) and 'main_integration_audit' in read(p)}
    need(set(actual) == set(pins['old_manifests']) | set(NEW_PATHS) and len(actual) == 39, 'Linked manifest set differs')
    changed_tops = set()
    for name, data in actual.items():
        link = data['main_integration_audit']
        need(link['report'] == 'verification/concise-audit.json' and link['report_sha256'] == report_sha,
             'Stale top report link: ' + name)
        need(all(current[p] == h for p, h in link['source_sha256'].items()), 'Stale top source link: ' + name)
        if name in pins['old_manifests']:
            previous = read(R / pins['old_manifests'][name]['path'])
            expected_fields = set(previous) | {'historical_main_integration_audits',
                'pre_calibration_bisector_manifest', 'calibration_bisector_checkpoint'}
            if name in CHANGED_TOPS:
                expected_fields.add('calibration_bisector_proof_successor')
                note = data['calibration_bisector_proof_successor']
                need(note['preservation_evidence'] == pins['proof_replacement'] and
                     note['old_source_sha256'] == previous['main_integration_audit']['source_sha256'][CHANGED_MODULE] and
                     note['source_sha256'] == current[CHANGED_MODULE], 'Changed proof-top successor evidence differs')
                changed_tops.add(name)
            need(set(data) == expected_fields, 'Unexpected top-level historical metadata fields: ' + name)
            for key, value in previous.items():
                if key not in {'main_integration_audit', 'historical_main_integration_audits'}:
                    need(data[key] == value, 'Historical proof claim changed: ' + name + ':' + key)
            need(data['historical_main_integration_audits'] ==
                 previous.get('historical_main_integration_audits', []) + [previous['main_integration_audit']],
                 'Top audit history not append-only: ' + name)
            need(data['pre_calibration_bisector_manifest'] == pins['old_manifests'][name], 'Predecessor artifact link differs')
            old_sources = previous['main_integration_audit']['source_sha256']
            need(set(link['source_sha256']) == set(old_sources), 'Historical top source scope changed')
            differences = {p for p, h in old_sources.items() if link['source_sha256'][p] != h}
            need(differences == ({CHANGED_MODULE} if name in CHANGED_TOPS else set()), 'Unexpected top proof-source delta')
        else:
            original = read(R / pins['new_manifests'][name]['frozen_path'])
            need(data['historical_direct_check_status'] == original['status'], 'New top lost direct-check status')
            need(all(data[k] == v for k, v in original.items() if k != 'status'), 'Frozen new proof claim changed')
            need(set(link['source_sha256']) == set(NEW_PATHS[name]), 'New top source scope differs')
            expected_fields = set(original) | {'historical_direct_check_status', 'main_integration_audit'}
            if name == 'integration-constructive-scope-completeness.json':
                expected_fields.add('proof_replacement')
                need(data['proof_replacement'] == pins['proof_replacement'], 'Separate replacement reference differs')
            need(set(data) == expected_fields, 'Unexpected new-top metadata fields')
    need(changed_tops == CHANGED_TOPS == set(rec['old_manifests_with_new_proof_successor']),
         'Exact two changed proof-top links differ')
    links = sorted('verification/' + name for name in actual)
    need(links == sorted(rec['linked_manifests']), 'Reconciliation linked set differs')
    result = {'status': 'passed', 'time_utc': now(), 'goal_status': 'active',
        'main_report_sha256': report_sha, 'reconciliation_sha256': sha(R / RECONCILIATION),
        'source_ledger_report_sha256': sha(V / 'source-ledger-audit.json'),
        'foundation_report_sha256': sha(V / 'foundation-core-audit.json'),
        'type_boundary_sha256': sha(V / 'concise-completeness-type-axioms.json'),
        'source_files': len(current), **c['counts'],
        'staged_records': len(stages), 'staged_integrated': len(stages), 'pending_staged': 0,
        'source_whole': 35, 'source_components': 136, 'separate_corrections': 3,
        'main_linked_manifests': len(links), 'linked_manifests': links,
        'old_proof_successor_stages': sorted(changed_stage_sources), 'old_proof_successor_manifests': sorted(changed_tops),
        'original_snapshot_unchanged': c['original_snapshot']['unchanged'],
        'original_snapshot': c['original_snapshot'],
        'original_nonmetadata_unchanged': c['original_snapshot_classification']['non_metadata']['unchanged'],
        'original_snapshot_classification': c['original_snapshot_classification'],
        'original_metadata_changes': c['original_snapshot_classification']['metadata']['changed'],
        'snapshot_metadata_adjustment': pins['snapshot_metadata_adjustment'],
        'snapshot_helper_sha256': sha(D / 'metadata_snapshot.py'),
        'metadata_aware_review': pins['metadata_aware_review'],
        'preserved_artifacts_checked': c['preserved_artifacts_checked'],
        'helper_sha256': sha(Path(__file__)), 'input_pins_sha256': sha(D / 'checkpoint-inputs.json'),
        'scope': 'Exact current source, declaration, statement-axiom, route, ledger and documentation evidence reconciled. All frozen predecessor claims remain unchanged; the two affected old proof linkages have explicit audited successors. The foundational goal remains active.'}
    if args.apply:
        need(not (R / FRESHNESS).exists(), 'Final freshness report already exists')
        (R / FRESHNESS).write_text(dump(result))
    print(dump({'applied': args.apply, 'result': result}))


if __name__ == '__main__':
    main()
