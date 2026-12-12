from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

J = Path(__file__).resolve().parent
R = J.parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
prior = [J / 'completed-joint-checkpoint.json', J / 'completed-operator-construction-checkpoint.json']
packages = {}
for p in prior:
    for name, row in read(p)['packages'].items():
        manifest = R / row['manifest']
        assert sha(manifest) == row['sha256']
        packages[name] = manifest
for name in ['member-scalar-bridge', 'operator-field-analysis', 'incidence-halving',
             'characteristic-boundary', 'fixed-point-boundary', 'halving-uniqueness',
             'incidence-operator-extension', 'conditional-halving']:
    packages[name] = J / name / 'checkpoint/manifest.json'
packages['halving-guard-diagnostic'] = J / 'halving-certificate/diagnostic-checkpoint/manifest.json'
verified = {}
for name, manifest in packages.items():
    data = read(manifest)
    for rel, h in data['files'].items():
        assert sha(manifest.parent / rel) == h, (name, rel)
    verified[name] = {'manifest': str(manifest.relative_to(R)), 'sha256': sha(manifest),
                      'verified_files': len(data['files'])}
snapshot = R / 'provenance/source-snapshot.json'
original = Path(read(snapshot)['source'])
original_changes, copied_changes = [], []
for rel, h in read(snapshot)['files'].items():
    if not (original / rel).is_file() or sha(original / rel) != h:
        original_changes.append(rel)
    if rel.startswith('Drk/') or rel == 'Drk.lean':
        if not (R / rel).is_file() or sha(R / rel) != h:
            copied_changes.append(rel)
assert original_changes == ['papers/no-free-parameters/.DS_Store']
assert not copied_changes
main_audit = R / 'verification/concise-audit.json'
assert sha(main_audit) == '992b2d32cc22bff0758d066bbf99e38de020b9809eb7efe420b697ade45c2f07'
main_sources = read(main_audit)['source_sha256']
assert len(main_sources) == 166
for rel, h in main_sources.items():
    assert sha(R / rel) == h, rel
report = {
    'status': 'geometric-halving-construction-and-conditional-native-membership-verified-foundations-open',
    'time_utc': datetime.now(timezone.utc).isoformat(),
    'goal_completion_proved': False,
    'prior_checkpoints': {str(p.relative_to(R)): sha(p) for p in prior},
    'packages': verified,
    'all_frozen_file_bindings_rechecked': sum(x['verified_files'] for x in verified.values()),
    'proved_since_operator_checkpoint': [
        'The actual native reflection member supplies J and K to the constructed operator ring and its cubic identity through generic membership truth.',
        'In the exact phase-one complex companion model, every old generated operator preserves an integer lattice, so nonzero two has no inverse in that old ring.',
        'The admitted projective number line constructs halving through its literal join/meet division tree by incidence one+one; validity, additivity and doubling are proved.',
        'A larger generated operator ring includes this incidence halving, faithfully and properly contains the old ring, and makes its constructed nonzero two invertible.',
        'An additive halving operation is unique even among nonadditive competing halving maps, and commutes with every additive point map. Literal incidence halving instantiates this without a new existence premise.',
        'A Bool/xor model satisfies the extracted point-group, quarter-turn, reflection and non-null premises but has two=zero and no halving. It is only a countermodel to that premise subset.',
        'Absence of nonzero J-fixed points is equivalent to absence of two-torsion. Orthogonality plus anisotropy suffices, with a separate proof in the actual positive two-coordinate complex point form.',
        'The unchanged native checker accepts the exact conditional anisotropy -> nonzero diagonal -> additive halving commuting with J. Exact proof/formula codes and same-datum conditional solution membership are proved.'
    ],
    'foundations_still_required': {
        'geometry': 'Primitive incidence/polarity and point-group foundations have not been reconstructed independently of the complex interpretation.',
        'native_halving': 'Anisotropy and nonzero diagonal are explicit antecedents, not yet unconditionally proved native members. The source proof of halving still obtains denominator nonzeroness through the complex readout.',
        'field': 'The larger generated ring has an inverse of two; inverses for all nonzero elements, completion, and identification with the complete datum scalar carrier are not proved.',
        'axioms': 'Init-only presentation and raw acceptance closures are audited separately from quotient principles and semantic bridges retaining Classical.choice, Quot.sound and propext. Mathlib remains in geometric interpretation.',
        'membership': 'Full generated-ring and geometric foundation propositions are not yet all independently encoded and proved as native members.',
        'existence_and_uniqueness': 'Source admission and primitive realization existence remain. Unique halving, point-level J-fixed-point properties, unique output per admitted input, and four-event return do not prove unique primitive whole-datum realization.',
        'non_null': 'Non-null existence has not been shown to be the sole remaining premise.'
    },
    'preservation': {'snapshot_sha256': sha(snapshot), 'original_files_compared': len(read(snapshot)['files']),
                     'original_nonmetadata_files_unchanged': True, 'known_metadata_changes': original_changes,
                     'copied_Drk_snapshot_files_unchanged': True,
                     'copied_Drk_snapshot_files': sum(p.startswith('Drk/') or p == 'Drk.lean' for p in read(snapshot)['files']),
                     'main166_source_manifest_sha256': sha(main_audit),
                     'main166_Lean_sources_rehashed': len(main_sources),
                     'main166_Lean_sources_modified_by_this_work': False},
    'integration_scope': 'The first NativeJoint library integration is a separate frozen-cohort fresh-source build. These newer mathematical packages remain separately verified until its later supplement.',
    'helper_sha256': sha(Path(__file__).resolve()),
}
out = J / 'completed-halving-construction-checkpoint.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'checkpoint': str(out), 'sha256': sha(out), 'packages': len(verified),
                  'verified_files': report['all_frozen_file_bindings_rechecked']}))
