"""Read-only final reconciliation; --apply writes only the freshness JSON."""
import argparse
from pathlib import Path
from checkpoint_common import R, V, D, PINS, NEW_PATHS, RECONCILIATION, FRESHNESS, context, sha, read, dump, need, now
from finalize_checkpoint import NOTE_SCOPE


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    c = context()
    current, report_sha = c['current'], c['report_sha256']
    for e in c['stages']:
        need('integrated_successor' in e, 'Pending staging record: ' + e['path'])
        a = e['integrated_successor']
        need(a['report'] == 'verification/concise-audit.json' and a['report_sha256'] == report_sha
             and a['source_sha256'] == current[a['path']], 'Stale stage successor: ' + e['path'])
        for other in e.get('additional_integrated_successors', []):
            need(other['source_sha256'] == current[other['path']], 'Stale additional successor')
    linked = []
    for p in V.glob('integration-*.json'):
        m = read(p)
        if not isinstance(m, dict) or 'main_integration_audit' not in m:
            continue
        linked.append(p.name)
        a = m['main_integration_audit']
        need(a['report'] == 'verification/concise-audit.json' and a['report_sha256'] == report_sha
             and bool(a['source_sha256']), 'Stale main integration link: ' + p.name)
        need(all(current[q] == h for q, h in a['source_sha256'].items()), 'Stale source link: ' + p.name)
    need(set(linked) == set(PINS['old_manifests']) | set(NEW_PATHS) and len(linked) == 33,
         'Linked manifest census mismatch')
    for name, item in PINS['old_manifests'].items():
        need(sha(R / item['path']) == item['sha256'], 'Predecessor copy changed')
        prior, m = read(R / item['path']), read(V / name)
        for key, value in prior.items():
            if key not in ('main_integration_audit', 'historical_main_integration_audits'):
                need(m[key] == value, 'Historical manifest field changed: ' + name + ':' + key)
        need(m['historical_main_integration_audits'] == prior.get('historical_main_integration_audits', []) + [prior['main_integration_audit']],
             'Integration history not exactly append-only: ' + name)
        need(m['pre_domain_frame_manifest'] == item, 'Incorrect predecessor manifest pointer')
        changed = {q: h for q, h in prior['main_integration_audit']['source_sha256'].items() if current[q] != h}
        need(set(changed) <= {'Concise/ConstructiveCompleteness.lean'}, 'Unexpected historical source replacement')
        note = m['domain_frame_checkpoint']
        need(note['report'] == 'verification/concise-audit.json' and note['report_sha256'] == report_sha, 'Stale checkpoint note')
        need({n['path']: n['predecessor_source_sha256'] for n in note['proof_successors']} == changed, 'Incomplete proof successor note')
        for n in note['proof_successors']:
            need(n['successor_source_sha256'] == current[n['path']] and
                 n['successor_evidence'] == 'verification/integration-empty-completeness-children.json' and
                 n['preservation_scope'] == NOTE_SCOPE, 'Wrong successor scope/hash')
        need(set(m) == set(prior) | {'historical_main_integration_audits', 'pre_domain_frame_manifest', 'domain_frame_checkpoint'},
             'Unexpected old manifest fields')
    for name, item in PINS['new_manifests'].items():
        need(sha(R / item['frozen_path']) == item['sha256'], 'Frozen new candidate evidence changed')
        m, prior = read(V / name), read(R / item['frozen_path'])
        need(m['historical_direct_check_status'] == prior['status'], 'Lost direct-check status')
        need(all(m[k] == value for k, value in prior.items() if k != 'status'), 'New proof evidence overwritten')
        need(set(m) == set(prior) | {'historical_direct_check_status', 'main_integration_audit'}, 'Unexpected new manifest fields')
        need(m['main_integration_audit']['source_sha256'] == {p: current[p] for p in NEW_PATHS[name]}, 'New source linkage differs')
    rec = read(R / RECONCILIATION)
    need(rec['status'] == 'passed' and rec['report_sha256'] == report_sha and rec['source_sha256'] == current
         and rec['goal_status'] == 'active', 'Reconciliation stale or goal overstated')
    need(all(rec[k] == value for k, value in c['counts'].items()), 'Dynamic report counts mismatch')
    need(rec['new_private_main_owned_matches'] == c['private_owned_matches'], 'New owned evidence mismatch')
    need((rec['preserved_completeness_owned_types'], rec['preserved_other_completeness_bodies'],
          rec['changed_completeness_bodies'], rec['unchanged_membership_owned_declarations'],
          rec['unchanged_radial_log_owned_declarations']) == (10,9,1,18,26) and
         rec['empty_axiom_finite_child_helper'] is True, 'Child-proof preservation scope changed')
    need((rec['source_files'], rec['staged_total'], rec['staged_integrated'], rec['pending_staged'], rec['main_linked_manifests']) == (102,80,80,0,33), 'Reconciliation scope census mismatch')
    need((rec['ledger_whole'],rec['ledger_components'],rec['checked_corrections']) == (32,133,3), 'Source census mismatch')
    need(rec['source_ledger_report_sha256'] == sha(V/'source-ledger-audit.json') and rec['foundation_report_sha256'] == sha(V/'foundation-core-audit.json'), 'Audit pointers stale')
    for key, path in [('finalizer_sha256','finalize_checkpoint.py'),('common_guards_sha256','checkpoint_common.py'),
                      ('documentation_helper_sha256','documentation.py'),('input_pins_sha256','checkpoint-inputs.json')]:
        need(rec[key] == sha(D/path), 'Prepared helper changed: '+path)
    need(set(rec['documentation_sha256']) == set(PINS['documentation_sha256']), 'Documentation inventory incomplete')
    need(all(sha(R/p) == h for p,h in rec['documentation_sha256'].items()), 'Finalized documentation changed')
    summary = {'status':'passed','time_utc':now(),'main_report_sha256':report_sha,
        'source_files':len(current),'original_snapshot_files':c['original_snapshot_files'],
        'copied_Drk_files':c['copied_Drk_files'],'linked_manifests':sorted('verification/'+n for n in linked),
        'staged_records':len(c['stages']),'staged_integrated':80,'pending_staged':0,
        'preserved_artifact_hashes_checked':c['preserved_artifacts_checked'],
        'foundation_report_sha256':sha(V/'foundation-core-audit.json'),
        'source_ledger_report_sha256':sha(V/'source-ledger-audit.json'),
        'reconciliation_sha256':sha(R/RECONCILIATION),**c['counts'],
        'empty_axiom_soundness_owned':19,'empty_axiom_inverse_owned':60,
        'empty_axiom_direct_witness_owned':10,'legacy_witness_owned':2,'encoded_sound_axioms':[],
        'new_private_main_owned_matches':c['private_owned_matches'],
        'source_whole':32,'source_components':133,'separate_corrections':3,
        'helper_sha256':sha(Path(__file__)),'goal_status':'active'}
    if args.apply:
        (R/FRESHNESS).write_text(dump(summary))
    print(dump({'applied':args.apply,'summary':summary}))


if __name__ == '__main__':
    main()
