"""Finalize constructive-scope, frame-extension and bisector metadata only, after fresh gates.

Default validates every gate and prints the proposed changes. --apply writes
only reviewed documentation, staging metadata, integration links and reconciliation.
Never modifies Lean, compiled artifacts, source ledger or immutable evidence.
"""
import argparse
from copy import deepcopy
from pathlib import Path
import hashlib
from checkpoint_common import R, V, D, PINS, NEW_PATHS, RECONCILIATION, context, sha, read, dump, need, now
from documentation import changes as documentation_changes

NOTE_SCOPE = ('All 101 predecessor proof-module sources are unchanged; only the umbrella adds four new modules. '
              'No old proof-body, type or axiom-preservation claim is replaced or extended. '
              'Earlier manifest fields retain their exact historical meaning; the new checkpoint only appends current audit linkage.')


def get_field(data, keys):
    for key in keys:
        data = data[key]
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    c = context()
    current, report_sha, counts = c['current'], c['report_sha256'], c['counts']
    need(sha(V / 'staged-drafts.json') == PINS['pre_finalization_stages_sha256'], 'Staging changed since finalizer review')
    for name, digest in PINS['documentation_sha256'].items():
        need(sha(R / name) == digest, 'Documentation changed since finalizer review: ' + name)
    for name, item in PINS['old_manifests'].items():
        need(sha(V / name) == sha(R / item['path']) == item['sha256'], 'Predecessor top or immutable copy changed: ' + name)
    for name, item in PINS['new_manifests'].items():
        need(sha(V / name) == sha(R / item['frozen_path']) == item['sha256'], 'New top or private candidate manifest changed: ' + name)
        m = read(V / name)
        for rule in item['field_checks']:
            need(get_field(m, rule['keys']) == rule['value'], 'Private evidence field differs: ' + name + ':' + '.'.join(rule['keys']))
    changes = {}
    stages = deepcopy(c['stages'])
    pending = [e for e in stages if 'integrated_successor' not in e]
    need({e['path']: e['intended_successor'] for e in pending} == PINS['pending_stages'],
         'Pending stage set differs from the exact four reviewed sources')
    for e in stages:
        previous = e.get('integrated_successor')
        successor = previous['path'] if previous else e['intended_successor']
        if previous:
            need(previous['source_sha256'] == current[successor], 'Historical stage source unexpectedly changed')
        if not previous:
            need((R / e['verification_manifest']).is_file(), 'Missing staging verification manifest')
            e.setdefault('historical_check_status', e['status'])
            e.setdefault('historical_scope', e['scope'])
            e['status'] = 'historical-checked-draft-with-integrated-successor'
            e['scope'] = 'Historical separately checked draft with a fully audited canonical successor. Original bytes and direct-check scope remain preserved; this draft is not separately imported or counted twice.'
        e['integrated_successor'] = {'path': successor, 'source_sha256': current[successor],
            'verification_status': 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
            'report': 'verification/concise-audit.json', 'report_sha256': report_sha}
        for other in e.get('additional_integrated_successors', []):
            need(other['source_sha256'] == current[other['path']], 'Additional historical stage source changed')
    need(len(stages) == 84 and all('integrated_successor' in e for e in stages), 'Stage finalization incomplete')
    changes[V / 'staged-drafts.json'] = dump(stages)
    actually_linked = {p.name for p in V.glob('integration-*.json') if isinstance(read(p), dict) and 'main_integration_audit' in read(p)}
    need(actually_linked == set(PINS['old_manifests']) and len(actually_linked) == 33,
         'Existing linked manifests differ from reviewed thirty-three')
    linked = []
    for name in sorted(set(PINS['old_manifests']) | set(NEW_PATHS)):
        p = V / name
        m = read(p)
        previous = m.get('main_integration_audit')
        if previous:
            need('scope_frame_bisector_checkpoint' not in m and 'pre_scope_frame_bisector_manifest' not in m,
                 'This finalizer already ran or checkpoint fields conflict')
            paths = list(previous['source_sha256'])
            m.setdefault('historical_main_integration_audits', []).append(deepcopy(previous))
            need(all(current[q] == h for q,h in previous['source_sha256'].items()),
                 'Old linked proof source unexpectedly changed: ' + name)
            m['pre_scope_frame_bisector_manifest'] = PINS['old_manifests'][name]
            m['scope_frame_bisector_checkpoint'] = {
                'report': 'verification/concise-audit.json', 'report_sha256': report_sha,
                'scope': NOTE_SCOPE}
        else:
            paths = NEW_PATHS[name]
            m['historical_direct_check_status'] = m['status']
            m['status'] = 'full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed'
        m['main_integration_audit'] = {'status': 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
            'report': 'verification/concise-audit.json', 'report_sha256': report_sha,
            'source_sha256': {q: current[q] for q in paths}}
        changes[p] = dump(m)
        linked.append(str(p.relative_to(R)))
    need(len(linked) == 36, 'Expected thirty-six linked manifests')
    changes.update(documentation_changes(c))
    summary = {'status': 'passed', 'time_utc': now(), 'report_sha256': report_sha,
        'source_sha256': current, 'source_files': len(current), **counts,
        'foundation_modules': len(c['foundation']['module_counts']),
        'foundation_declarations': c['foundation']['declaration_count'],
        'foundation_theorems': c['foundation']['theorem_count'],
        'empty_axiom_soundness_declarations': 19, 'empty_axiom_inverse_declarations': 60,
        'empty_axiom_direct_witness_declarations': 10, 'legacy_witness_declarations': 2,
        'encoded_sound_axioms': [], 'new_private_main_owned_matches': c['private_owned_matches'],
        'unchanged_previous_source_modules': 101,
        'constructive_scope_empty_owned': 35, 'legacy_scope_bridge_owned': 68,
        'frame_extension_owned': 52, 'bisector_descent_owned': 20,
        'unchanged_completeness_owned': 10, 'unchanged_membership_owned_declarations': 18,
        'unchanged_radial_log_owned_declarations': 26,
        'completeness_scope': 'Exactly the inherited closed recognized Trace fragment, with truth as a metatheorem hypothesis; no all-language completeness or total proof search claim.',
        'ledger_whole': 33, 'ledger_components': 134, 'checked_corrections': 3,
        'staged_total': len(stages), 'staged_integrated': len(stages), 'pending_staged': 0,
        'main_linked_manifests': len(linked), 'linked_manifests': linked,
        'original_snapshot_unchanged': True, 'copied_Drk_unchanged': True,
        'preserved_artifacts_checked': c['preserved_artifacts_checked'],
        'source_ledger_report_sha256': sha(V / 'source-ledger-audit.json'),
        'foundation_report_sha256': sha(V / 'foundation-core-audit.json'),
        'finalizer_sha256': sha(Path(__file__)), 'common_guards_sha256': sha(D / 'checkpoint_common.py'),
        'documentation_helper_sha256': sha(D / 'documentation.py'),
        'input_pins_sha256': sha(D / 'checkpoint-inputs.json'),
        'documentation_sha256': {name: hashlib.sha256(changes[R / name].encode()).hexdigest() for name in PINS['documentation_sha256']},
        'goal_status': 'active',
        'scope': 'Additive integration only. The constructive list scope core has 35 empty-axiom owned declarations while retaining inherited syntax imports and exact all-input legacy equivalence; no existing completeness or membership implementation is changed. Explicit frame identification is constructed only for transverse vector-calibrated O,X,r,O+X+r completions, with all-node validity. The actual signed bisector zero locus descends to all three projective classes on the exact nonnull-focus domain, including isotropic test rays. Whole internal certification and scalar/module foundations remain separate.' }
    changes[R / RECONCILIATION] = dump(summary)
    # All guards and bounded documentation changes complete before the first write.
    allowed = {V / 'staged-drafts.json', R / RECONCILIATION,
               *(R / n for n in PINS['documentation_sha256']),
               *(V / n for n in set(PINS['old_manifests']) | set(NEW_PATHS))}
    need(set(changes) == allowed, 'Unexpected metadata output path')
    if args.apply:
        for path, text in changes.items():
            path.write_text(text)
    print(dump({'applied': args.apply, 'files': len(changes),
                'paths': [str(p.relative_to(R)) for p in sorted(changes)], 'summary': summary}))


if __name__ == '__main__':
    main()
