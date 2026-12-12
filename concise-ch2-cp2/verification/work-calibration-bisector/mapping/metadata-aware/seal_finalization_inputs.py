"""Prepare finalization pins only after root's main and source audits pass.

This helper writes a new private checkpoint-inputs.json; it never changes the
main checkpoint. Run it only when the independent reviews have approved the
candidate files and the two-row mapping plus old-evidence refresh have passed.
"""
from pathlib import Path
import hashlib
import argparse
import json
from metadata_snapshot import check_original_snapshot, check_metadata_adjustment, check_metadata_review

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R / 'verification'
D = Path(__file__).resolve().parent
Q = D.parents[1]
B = V / 'calibration-bisector-baseline'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--metadata-review-sha256', required=True)
    args = parser.parse_args()
    review_path = D / 'independent-metadata-review.json'
    review_pin = {'path': str(review_path.relative_to(R)), 'sha256': args.metadata_review_sha256}
    check_metadata_review(R, D, review_pin)
    output = D / 'checkpoint-inputs.json'
    assert not output.exists(), 'Final pins already sealed; preserve/review before replacement'
    baseline = read(B / 'manifest.json')
    assert sha(B / 'manifest.json') == '34e40a88b262119cd767033d69539ce783ddca9ef922ddd39b3970795c80db18'
    peer_path = Q / 'direct-scope/finalizer-static-review.json'
    assert sha(peer_path) == 'fcf721c2cb958c7eb31a51341d9c1f8ef5a58c52d242dcb382dffbad8df263e1'
    peer = read(peer_path)
    assert peer['status'] == 'static-finalization-review-passed' and peer['unresolved'] == []
    assert all(sha(D.parent / name) == digest for name, digest in peer['reviewed_sha256'].items())
    report_path = V / 'concise-audit.json'
    report = read(report_path)
    assert report['status'] == 'passed' and sha(report_path) != baseline['main_report_sha256']
    current = {str(p.relative_to(R)): sha(p)
        for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    assert len(current) == 111 and current == report['source_sha256']
    assert sha(R / 'scripts/check_concise.py') == report['audit_script_sha256']
    check_original_snapshot(report, R)
    adjustment_path = Q / 'metadata-audit-adjustment.json'
    adjustment = {'path': str(adjustment_path.relative_to(R)), 'sha256': sha(adjustment_path)}
    check_metadata_adjustment(report, R, adjustment, current)
    application_path = Q / 'application-result.json'
    application = read(application_path)
    assert application['source_sha256'] == current and application['stages'] == 90
    source_audit = read(V / 'source-ledger-audit.json')
    assert source_audit['status'] == 'passed' and source_audit['concise_audit_sha256'] == sha(report_path)
    assert source_audit['ledger_sha256'] == sha(R / 'provenance/compact-dual-source-ledger.json')
    assert (source_audit['whole_assertions_proved'], source_audit['checked_component_records'],
            source_audit['checked_correction_records']) == (35, 136, 3)
    stage_path = V / 'staged-drafts.json'
    stages = read(stage_path)
    pending = {row['path']: row['intended_successor'] for row in stages if 'integrated_successor' not in row}
    assert len(stages) == 90 and len(pending) == 6
    old_manifests = {Path(p).name: {'path': str((B / p).relative_to(R)), 'sha256': h}
                     for p, h in baseline['manifest_current_links'].items()}
    assert len(old_manifests) == 36
    new_dirs = {
        'integration-projective-frame-calibration.json': 'projective-frame-calibration-checkpoint',
        'integration-bisector-readouts.json': 'bisector-readouts-checkpoint',
        'integration-constructive-scope-completeness.json': 'constructive-scope-completeness-checkpoint',
    }
    new_manifests = {}
    for name, folder in new_dirs.items():
        original_path = V / folder / 'manifest.json'
        original, top = read(original_path), read(V / name)
        assert all(top[k] == value for k, value in original.items())
        new_manifests[name] = {'frozen_path': str(original_path.relative_to(R)),
            'frozen_sha256': sha(original_path), 'top_before_sha256': sha(V / name), 'field_checks': []}
    scope_top = read(V / 'integration-constructive-scope-completeness.json')
    replacement = scope_top['proof_replacement']
    assert replacement['path'] == 'verification/constructive-completeness-scope-route-checkpoint/manifest.json'
    assert replacement['sha256'] == 'a561ebed34b12f0fa5ad9bdd3940f85fcd24169aba4aca2cc914b9fed886b025'
    assert sha(R / replacement['path']) == replacement['sha256']
    wanted = {'frame_calibration': 9, 'bisector_readouts': 6, 'pairing_maps': 6,
              'direct_scope': 1, 'scope_legacy': 3, 'scope_membership': 3}
    assert report['calibration_bisector_audit']['route_counts'] == wanted
    contracts_path = Q / 'expected-owned-contract.json'
    contracts = read(contracts_path)
    assert {k: len(v) for k, v in contracts.items()} == {
        'Concise.ProjectiveFrameCalibration': 29, 'Concise.BisectorReadouts': 10,
        'Concise.PairingPreservingMaps': 17, 'Concise.ConstructiveScopeCompleteness': 93,
        'Concise.ConstructiveScopeLegacy': 3}
    assert {k: v['declarations'] for k, v in report['calibration_bisector_audit']['owned_modules'].items()} == contracts
    source_paths = {p for p in current if p not in read(B / 'verification/concise-audit.json')['source_sha256']}
    source_paths.add('Concise/ConstructiveCompleteness.lean')
    assert len(source_paths) == 6
    relocations = ['calibration-bisector-baseline', *new_dirs.values(),
                   'constructive-completeness-scope-route-checkpoint']
    immutable = {str((V / folder / 'relocation.json').relative_to(R)): sha(V / folder / 'relocation.json')
                 for folder in relocations}
    doc_names = ['README.md', 'docs/foundations-audit.md', 'docs/concise-obligations.md',
                 'docs/compact-dual-source-ledger.md', 'docs/next-algebraic-mappings.md']
    assert all(sha(R / name) == baseline['files'][name] for name in doc_names)
    pins = {'ready': True, 'pending': [], 'baseline_manifest_sha256': sha(B / 'manifest.json'),
        'main_report_sha256': sha(report_path), 'checker_sha256': report['audit_script_sha256'],
        'audit_helpers_sha256': report['audit_helpers_sha256'],
        'snapshot_metadata_adjustment': adjustment, 'metadata_aware_review': review_pin,
        'application_result': {'path': str(application_path.relative_to(R)), 'sha256': sha(application_path)},
        'source_pins': {p: current[p] for p in sorted(source_paths)},
        'type_boundary_sha256': sha(V / 'concise-completeness-type-axioms.json'),
        'new_owned_contracts': contracts, 'new_route_counts': wanted, 'proof_replacement': replacement,
        'old_manifests': old_manifests, 'new_manifests': new_manifests,
        'pre_finalization_stages_sha256': sha(stage_path), 'pending_stages': pending,
        'documentation_sha256': {n: sha(R / n) for n in doc_names},
        'immutable_relocations': immutable,
        'extra_immutable_files': [{'path': str(contracts_path.relative_to(R)), 'sha256': sha(contracts_path)},
            {'path': str(peer_path.relative_to(R)), 'sha256': sha(peer_path)},
            review_pin, adjustment,
            {'path': str((D / 'metadata_snapshot.py').relative_to(R)), 'sha256': sha(D / 'metadata_snapshot.py')}],
        'scope': 'Exact post-main/source-audit preparation pins; proof replacement is separate from the frozen canonical scope package.'}
    output.write_text(json.dumps(pins, indent=2) + '\n')
    print(json.dumps({'path': str(output), 'sha256': sha(output), 'status': 'sealed-private-finalization-inputs'}, indent=2))


if __name__ == '__main__':
    main()
