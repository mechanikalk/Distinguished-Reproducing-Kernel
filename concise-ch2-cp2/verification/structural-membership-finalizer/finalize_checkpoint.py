"""Finalize structural membership and radial log metadata only, after fresh gates.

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

NOTE_SCOPE = ('The same ProofMember definition and all fourteen previous owned declaration types and universes are preserved. '
              'Six existing theorem proof bodies are intentionally replaced; eight old owned bodies, including ProofMember, are unchanged. '
              'original proof-body, ownership and axiom claims remain historical statements about their frozen predecessors.')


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
         'Pending stage set differs from the exact three reviewed sources')
    for e in stages:
        previous = e.get('integrated_successor')
        successor = previous['path'] if previous else e['intended_successor']
        if previous and previous['source_sha256'] != current[successor]:
            need(successor == 'Concise/SolutionMembership.lean', 'Unexpected historical stage successor replacement')
            e.setdefault('historical_integrated_successors', []).append(deepcopy(previous))
            e['structural_membership_successor_note'] = NOTE_SCOPE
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
            if other['source_sha256'] != current[other['path']]:
                need(other['path'] == 'Concise/SolutionMembership.lean', 'Unexpected additional source replacement')
                e.setdefault('historical_additional_integrated_successors', []).append(deepcopy(other))
            other['source_sha256'] = current[other['path']]
    need(len(stages) == 76 and all('integrated_successor' in e for e in stages), 'Stage finalization incomplete')
    changes[V / 'staged-drafts.json'] = dump(stages)
    actually_linked = {p.name for p in V.glob('integration-*.json') if isinstance(read(p), dict) and 'main_integration_audit' in read(p)}
    need(actually_linked == set(PINS['old_manifests']) and len(actually_linked) == 27,
         'Existing linked manifests differ from reviewed twenty-seven')
    linked = []
    for name in sorted(set(PINS['old_manifests']) | set(NEW_PATHS)):
        p = V / name
        m = read(p)
        previous = m.get('main_integration_audit')
        if previous:
            need('structural_membership_checkpoint' not in m and 'pre_structural_membership_manifest' not in m,
                 'This finalizer already ran or checkpoint fields conflict')
            paths = list(previous['source_sha256'])
            m.setdefault('historical_main_integration_audits', []).append(deepcopy(previous))
            replaced = {q: h for q, h in previous['source_sha256'].items() if current[q] != h}
            need(set(replaced) <= {'Concise/SolutionMembership.lean'}, 'Unexpected old linked source replacement: ' + name)
            m['pre_structural_membership_manifest'] = PINS['old_manifests'][name]
            m['structural_membership_checkpoint'] = {
                'report': 'verification/concise-audit.json', 'report_sha256': report_sha,
                'proof_successors': [{'path': q, 'predecessor_source_sha256': h,
                    'successor_source_sha256': current[q],
                    'successor_evidence': 'verification/integration-structural-membership.json',
                    'preservation_scope': NOTE_SCOPE} for q, h in replaced.items()],
                'scope': ('Current linked sources and their dependency closures passed the fresh combined audit. '
                          'All original manifest fields, including prior proof_successor and dependency_refresh claims, '
                          'retain their historical meaning; no old proof-body equality is reasserted for changed proofs.')}
        else:
            paths = NEW_PATHS[name]
            m['historical_direct_check_status'] = m['status']
            m['status'] = 'full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed'
        m['main_integration_audit'] = {'status': 'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
            'report': 'verification/concise-audit.json', 'report_sha256': report_sha,
            'source_sha256': {q: current[q] for q in paths}}
        changes[p] = dump(m)
        linked.append(str(p.relative_to(R)))
    need(len(linked) == 30, 'Expected thirty linked manifests')
    changes.update(documentation_changes(c))
    summary = {'status': 'passed', 'time_utc': now(), 'report_sha256': report_sha,
        'source_sha256': current, 'source_files': len(current), **counts,
        'foundation_modules': len(c['foundation']['module_counts']),
        'foundation_declarations': c['foundation']['declaration_count'],
        'foundation_theorems': c['foundation']['theorem_count'],
        'empty_axiom_soundness_declarations': 19, 'empty_axiom_inverse_declarations': 60,
        'empty_axiom_direct_witness_declarations': 10, 'legacy_witness_declarations': 2,
        'encoded_sound_axioms': [], 'new_private_main_owned_matches': c['private_owned_matches'],
        'preserved_membership_owned_types': 14, 'preserved_membership_source_headers': 12, 'membership_definition_preserved': True,
        'completeness_scope': 'Exactly the inherited closed recognized Trace fragment, with truth as a metatheorem hypothesis; no all-language completeness or total proof search claim.',
        'ledger_whole': 32, 'ledger_components': 131, 'checked_corrections': 2,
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
        'scope': 'Direct structural completeness and membership remove the targeted old proof dependencies while preserving actual state semantics and public types. Measured classical/library dependencies remain. Two radial-log source assertions are checked with exact physical/log domains and explicit compact normalization; all-pairs log guards, independent tensor identification, scalar/module foundations and whole geometric internal certification remain separate.'}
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
