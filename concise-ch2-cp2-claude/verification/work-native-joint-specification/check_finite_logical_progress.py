"""Recheck the completed private packages and record unfinished proof work.
This is a progress checkpoint, not a completion or foundational-closure claim.
"""
from pathlib import Path
import hashlib, json
J = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
packages = {
    'extensions/checkpoint/manifest.json': '7c56efcaa65d58ec2cabf05a9a341a799f9cb4fa1d3483440adf38a4085a9a0e',
    'elaboration/sentence-checkpoint/manifest.json': '87e55d7080771a0b7e406a30c451c7ef883cd383d62c12fcb97920c344f0852f',
    'algebra/checkpoint/manifest.json': 'd46282f54aeaf178fcfd44070621f75d1d427eac0cb12147867d6d93df447ad4',
    'elaboration/rule-checkpoint/manifest.json': '5d8e7e9476308bab3e2b5d7a0149b3ef7104384e6c5024ce52d19438b01d700e',
    'finite/checkpoint/manifest.json': 'c693b1285a762a2e80cb7755b2d49b4e2a7aaacf02c4a34f42220569709eae1f',
    'certificates-audit/checkpoint/manifest.json': '076ac3f74d291e38d6c30bbb1fbe34f546d174468f39dbee2fed81fb84a2ab6a',
    'adjoint-certificates-audit/checkpoint/manifest.json': '669aa86b924aed6f89b8ff6a9df0b33dc0c5d453bd5641d41585f33b7592ea08'}
checked = {}
for name, expected in packages.items():
    manifest = J / name
    assert sha(manifest) == expected, name
    data = read(manifest)
    for relative, expected_file in data['files'].items():
        assert sha(manifest.parent / relative) == expected_file, (name, relative)
    checked[name] = {'manifest_sha256': expected, 'files_rehashed': len(data['files'])}
root = J / 'joint-proof'
passed = read(root / 'uniqueness-build-2/result.json')
assert passed['exit_code'] == 0 and passed['bound_inputs_unchanged']
assert sha(root / 'NativeJointOutputUniquenessCertificate.lean') == passed['source_sha256']
assert sha(root / 'NativeJointOutputUniquenessCertificate.olean') == passed['artifact_sha256']
probe = read(root / 'relation-probe-1/result.json')
assert probe['exit_code'] == 0 and probe['bound_inputs_unchanged']
assert (root / 'relation-probe-1/compile.log').read_text().strip().splitlines() == ['true', 'true']
drafts = {p.name: sha(p) for p in [root / 'NativeJointRelationUniquenessCertificate.lean',
    root / 'NativeJointUniquenessMeaning.lean', root / 'NativeJointSpecificationCertificate.lean']}
result = {'status': 'private-progress-verified-goal-active', 'packages': checked,
    'new_root_kernel_result': {'path': 'joint-proof/uniqueness-build-2/result.json',
        'sha256': sha(root / 'uniqueness-build-2/result.json'),
        'claim': 'Generated input and both complete output fields with one shared companion imply equality of whole outputs.'},
    'relation_runtime_diagnostic_only': {'path': 'joint-proof/relation-probe-1/result.json',
        'sha256': sha(root / 'relation-probe-1/result.json'), 'kernel_acceptance_proved': False},
    'unfinished_source_hashes': drafts,
    'live_handles_last_verified': {'relation_original': 20109, 'relation_kernel_comparison': 61015},
    'live_observation_scope': 'Both handles were re-polled as running before this checkpoint; handles must be re-polled on continuation. Not a guarantee they remain running.',
    'remaining': ['Finish kernel acceptance of relation uniqueness and output existence, then the unchanged joint sentence.',
        'Complete extended and concrete rule numeral codecs and actual joint packet membership.',
        'Derive remaining scalar, logical and admission foundations from the intended primitive datum.',
        'Prove primitive realization coverage and the claimed unique fixed point beyond unique output for an admitted input.'],
    'full_joint_certificate_verified': False, 'joint_member_constructed': False,
    'foundations_eliminated': False, 'main_integration_performed': False}
target = J / 'finite-logical-progress-checkpoint.json'
assert not target.exists()
target.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'checkpoint': str(target), 'sha256': sha(target),
                  'packages': len(checked), 'files_rehashed': sum(x['files_rehashed'] for x in checked.values())}))
