"""Read-only final checkpoint checks; write the freshness report only with --apply."""
import argparse
from pathlib import Path
from checkpoint_common import R, V, D, PINS, NEW_PATHS, RECONCILIATION, FRESHNESS, context, sha, read, dump, need, now


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    c = context()
    current, report_sha = c['current'], c['report_sha256']
    stages = c['stages']
    for e in stages:
        need('integrated_successor' in e, 'Pending staging record: ' + e['path'])
        a = e['integrated_successor']
        need(a['report'] == 'verification/concise-audit.json' and a['report_sha256'] == report_sha and a['source_sha256'] == current[a['path']], 'Stale stage successor: ' + e['path'])
        for other in e.get('additional_integrated_successors', []):
            need(other['source_sha256'] == current[other['path']], 'Stale additional successor')
    linked = []
    for p in V.glob('integration-*.json'):
        m = read(p)
        if not isinstance(m, dict) or 'main_integration_audit' not in m:
            continue
        linked.append(p.name)
        a = m['main_integration_audit']
        need(a['report'] == 'verification/concise-audit.json' and a['report_sha256'] == report_sha and bool(a['source_sha256']), 'Stale main integration link: ' + p.name)
        need(all(current[q] == h for q, h in a['source_sha256'].items()), 'Stale source integration link: ' + p.name)
    need(set(linked) == set(PINS['old_manifests']) | set(NEW_PATHS) and len(linked) == 27, 'Linked manifest census mismatch')
    for name, item in PINS['old_manifests'].items():
        prior, current_manifest = read(R / item['path']), read(V / name)
        for key, value in prior.items():
            if key not in ('main_integration_audit', 'main_integration_status'):
                need(current_manifest[key] == value, 'Historical manifest field changed: ' + name + ':' + key)
        need(prior['main_integration_audit'] in current_manifest['historical_main_integration_audits'], 'Lost predecessor integration link')
        need(current_manifest['preserved_predecessor_manifest'] == item, 'Incorrect predecessor relocation link')
        changed = {q: h for q, h in prior['main_integration_audit']['source_sha256'].items() if current[q] != h}
        if changed:
            notes = current_manifest['proof_successors']
            need({n['path']: n['predecessor_source_sha256'] for n in notes} == changed, 'Proof successor note is incomplete')
            need(all(n['successor_source_sha256'] == current[n['path']] for n in notes), 'Proof successor hash is stale')
            need(all(n['preservation_scope'] == 'Existing public statement types and universes are preserved; proof bodies are intentionally replaced. Earlier type/body/axiom claims in this manifest describe the frozen predecessor only.' for n in notes), 'Historical proof scope weakened')
    for name in ('integration-constructive-formula-roundtrip.json', 'integration-witness.json'):
        m = read(V / name)
        need(m['proof_successors'] == [m['proof_successor']], 'Primary predecessor proof note missing')
    frozen_new = {'integration-empty-formula-inverse.json': 'empty-formula-inverse-checkpoint/manifest.json',
                  'integration-direct-witness.json': 'direct-witness-checkpoint/manifest.json',
                  'integration-radial-moment.json': 'radial-moment-checkpoint/manifest.json'}
    for name, frozen in frozen_new.items():
        m, prior = read(V / name), read(V / frozen)
        need(sha(V / frozen) == PINS['new_manifests'][name]['sha256'], 'New frozen candidate manifest changed')
        need(m['historical_direct_check_status'] == prior['status'], 'Lost private-check status')
        need(all(m[k] == value for k, value in prior.items() if k != 'status'), 'New candidate evidence silently overwritten')
    refresh = read(V / 'integration-soundness-consumers.json')['dependency_refresh']
    need(refresh['unchanged_bridge_source_sha256'] == current['Concise/ConstructiveCertifiedSoundness.lean'] and refresh['dependency_sha256'] == current['Concise/ConstructiveFormulaRoundtrip.lean'], 'Consumer dependency note stale')
    need(refresh['current_encoded_sound_axioms'] == [] and set(refresh['current_legacy_checked_sound_axioms']) == {'Classical.choice', 'Quot.sound', 'propext'}, 'Consumer interface axiom boundary incorrect')
    reconciliation = read(R / RECONCILIATION)
    need(reconciliation['status'] == 'passed' and reconciliation['report_sha256'] == report_sha and reconciliation['source_sha256'] == current and reconciliation['goal_status'] == 'active', 'Reconciliation stale or goal overstated')
    need(all(reconciliation[k] == value for k, value in c['counts'].items()), 'Reconciliation dynamic counts differ from fresh audit')
    need((reconciliation['source_files'], reconciliation['staged_total'], reconciliation['staged_integrated'], reconciliation['pending_staged'], reconciliation['main_linked_manifests']) == (97, 73, 73, 0, 27), 'Reconciliation scope census mismatch')
    need((reconciliation['ledger_whole'], reconciliation['ledger_components'], reconciliation['checked_corrections']) == (30, 127, 2), 'Reconciliation source census mismatch')
    need(reconciliation['source_ledger_report_sha256'] == sha(V / 'source-ledger-audit.json') and reconciliation['foundation_report_sha256'] == sha(V / 'foundation-core-audit.json'), 'Reconciliation audit links stale')
    need(reconciliation['finalizer_sha256'] == sha(D / 'finalize_checkpoint.py') and reconciliation['common_guards_sha256'] == sha(D / 'checkpoint_common.py') and reconciliation['input_pins_sha256'] == sha(D / 'checkpoint-inputs.json'), 'Prepared helper changed since finalization')
    need(set(reconciliation['documentation_sha256']) == set(PINS['documentation_sha256']), 'Documentation inventory incomplete')
    need(all(sha(R / p) == h for p, h in reconciliation['documentation_sha256'].items()), 'Finalized documentation changed')
    summary = {'status': 'passed', 'time_utc': now(), 'main_report_sha256': report_sha,
        'source_files': len(current), 'original_snapshot_files': c['original_snapshot_files'],
        'copied_Drk_files': c['copied_Drk_files'], 'linked_manifests': sorted('verification/' + n for n in linked),
        'staged_records': len(stages), 'pending_staged': 0,
        'preserved_artifact_hashes_checked': c['preserved_artifacts_checked'],
        'foundation_report_sha256': sha(V / 'foundation-core-audit.json'),
        'source_ledger_report_sha256': sha(V / 'source-ledger-audit.json'),
        'reconciliation_sha256': sha(R / RECONCILIATION),
        **c['counts'], 'empty_axiom_soundness_owned': 19, 'empty_axiom_inverse_owned': 60,
        'empty_axiom_direct_witness_owned': 10, 'legacy_witness_owned': 2,
        'encoded_sound_axioms': [], 'radial_owned': 75, 'radial_theorems': 64,
        'source_whole': 30, 'source_components': 127, 'separate_corrections': 2,
        'helper_sha256': sha(Path(__file__)), 'goal_status': 'active'}
    if args.apply:
        (R / FRESHNESS).write_text(dump(summary))
    print(dump({'applied': args.apply, 'summary': summary}))


if __name__ == '__main__':
    main()
