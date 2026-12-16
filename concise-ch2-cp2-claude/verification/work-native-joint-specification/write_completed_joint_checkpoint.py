"""Record completed conditional joint proof, without claiming foundational closure."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
J = Path(__file__).resolve().parent
R = J.parents[1]
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
out = J / 'completed-joint-checkpoint.json'
assert not out.exists()
packages = {}
for name, rel in {
    'raw_complete_certificate': 'joint-proof/final-raw-checkpoint',
    'compositional_original_identity_acceptance': 'compositional-accepted/checkpoint',
    'exact_semantic_interpretation': 'joint-semantic-audit/checkpoint',
    'fixed_solution_membership': 'membership/fixed-checkpoint',
    'quarter_turn': 'quarter-turn-certificate/checkpoint',
    'real_scalar_separation': 'scalar-model-diagnostic/checkpoint',
}.items():
    p = J / rel / 'manifest.json'
    m = read(p)
    for path, h in m['files'].items():
        assert sha(p.parent / path) == h, (name, path)
    packages[name] = {'manifest': str(p.relative_to(R)), 'sha256': sha(p),
                      'verified_files': len(m['files'])}
raw = read(J / 'joint-proof/final-raw-audit-3/summary.json')
meaning = read(J / 'joint-semantic-audit/checkpoint/summary.json')
membership = read(J / 'membership/fixed-checkpoint/summary.json')
assert raw['status'] == meaning['status'] == membership['status'] == 'passed'
assert raw['direct_raw_and_numeric_acceptance_axioms'] == []
assert meaning['fixed_corollaries'] == 2 and meaning['actual_compositional_node_checks_per_fixed_corollary'] == 569
assert meaning['Mathlib_retained'] and meaning['ComplexInterpretation_retained'] and meaning['source_admission_retained']
assert membership['owned_count'] == 9 and membership['source_admission_retained']
assert not membership['primitive_existence_proved']
old_path = R / 'verification/work-native-expansion-integration/completed-checkpoint.json'
old = read(old_path)
assert sha(old_path) == 'af2e709ebca8b5aa02c7bc00e46678c0c921825be8492aa17cf35b46948034e5'
old_drift = [row['path'] for row in old['evidence'] if sha(R / row['path']) != row['sha256']]
assert not old_drift, old_drift
snapshot = read(R / 'provenance/source-snapshot.json')
original = Path(snapshot['source'])
changed = [p for p, h in snapshot['files'].items() if not (original / p).is_file() or sha(original / p) != h]
assert changed == ['papers/no-free-parameters/.DS_Store'], changed
copied = {p: h for p, h in snapshot['files'].items() if p.startswith('Drk/')}
assert all(sha(R / p) == h for p, h in copied.items())
record = {
    'status': 'complete-conditional-joint-specification-and-membership-goal-active',
    'time_utc': datetime.now(timezone.utc).isoformat(), 'goal_status': 'active',
    'packages': packages,
    'closed_obligation': 'The literal complete conditional return Specification is generically checked, exactly encoded, interpreted as the original source statement, and carried as an actual solution member throughout the original execution history.',
    'exact_statement': 'For each face and generated/admitted input state, there exists a unique output satisfying the original return Specification.',
    'direct_raw_acceptance_axioms': [], 'direct_structural_numeric_acceptance_axioms': [],
    'boolean_and_original_checker_transfer_axioms': ['Quot.sound', 'propext'],
    'semantic_and_membership_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
    'fixed_membership_theorems': 9, 'checked_actual_proof_nodes': 569,
    'foundations_still_required': [
        'Scalar operations and an injective operation-preserving complex interpretation.',
        'Point/module/section carriers and ambient logical/type rules.',
        'Canonical kernel and unit phase/direction admission; primitive non-null existence has not been shown to be the only premise.',
        'Construction and characterization of primitive incidence/polarity and scalar structure.',
        'Coverage and uniqueness of primitive realizations under an explicitly specified equality or quotient.'
    ],
    'diagnostic_scope': {
        'real_scalar': 'Current scalar rules also admit a real interpretation and cannot certify a scalar square root of minus one in that same scalar sort.',
        'quarter_turn': 'A certified additive point map squares to point negation for unit phase; this is a different carrier from the original scalar sort.'
    },
    'main166_checkpoint': {'path': str(old_path.relative_to(R)), 'sha256': sha(old_path),
                          'all_evidence_hashes_unchanged': True, 'joint_package_integrated_into_main': False},
    'preservation': {'original_snapshot_files': len(snapshot['files']),
                     'original_nonmetadata_unchanged': True, 'metadata_changes': changed,
                     'copied_Drk_files_unchanged': len(copied)},
    'helper_sha256': sha(Path(__file__)),
    'next_mathematical_work': 'Construct scalar arithmetic from the certified point operation, with inherited point-group laws distinguished from derived scalar ring laws; prove and connect any additional inversion, conjugation and completeness requirements.'
}
out.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'checkpoint': str(out), 'sha256': sha(out), 'verified_package_files': sum(p['verified_files'] for p in packages.values()), 'goal_status': 'active'}))
