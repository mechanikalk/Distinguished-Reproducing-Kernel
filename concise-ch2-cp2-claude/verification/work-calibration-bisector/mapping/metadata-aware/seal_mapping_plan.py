"""Seal new ready mapping inputs after root's exact fresh111-source audit.

The independently reviewed unready candidate and helper are immutable. The
ready plan is a new file, with explicit report/checker hashes supplied by root.
No manuscript ledger or other main file is written by this helper.
"""
from pathlib import Path
import argparse
import hashlib
import json
from metadata_snapshot import check_original_snapshot, check_metadata_adjustment, check_metadata_review

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R / 'verification'
D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report-sha256', required=True)
    parser.add_argument('--checker-sha256', required=True)
    parser.add_argument('--metadata-review-sha256', required=True)
    args = parser.parse_args()
    review_path = D / 'independent-metadata-review.json'
    review_pin = {'path': str(review_path.relative_to(R)), 'sha256': args.metadata_review_sha256}
    check_metadata_review(R, D, review_pin)
    output = D / 'mapping-plan.json'
    assert not output.exists(), 'Ready plan already exists; preserve/review before changing it'
    candidate = D / 'mapping-plan-candidate.json'
    assert sha(candidate) == '80e95eb1a2ba8dcc517c096ab819cc1afb8c0fd0044b392b3b4aec026545b0c5'
    plan = read(candidate)
    assert plan['ready'] is False
    peer_path = D / 'independent-mapping-review.json'
    assert sha(peer_path) == '839614476f8cef9b14be46235d8bcd4be341ab9c61bcf1c81bacb13de85839fb'
    peer = read(peer_path)
    assert peer['status'] == 'passed-independent-source-scope-and-guarded-mapping-static-review'
    assert all(sha(R / p) == h for p, h in peer['reviewed_files'].items())
    report_path = V / 'concise-audit.json'
    report = read(report_path)
    assert sha(report_path) == args.report_sha256 and report['status'] == 'passed'
    assert sha(R / 'scripts/check_concise.py') == report['audit_script_sha256'] == args.checker_sha256
    current = {str(p.relative_to(R)): sha(p)
        for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
    assert len(current) == 111 and current == report['source_sha256']
    check_original_snapshot(report, R)
    adjustment_path = D.parents[1] / 'metadata-audit-adjustment.json'
    adjustment = {'path': str(adjustment_path.relative_to(R)), 'sha256': sha(adjustment_path)}
    check_metadata_adjustment(report, R, adjustment, current)
    assert sha(R / 'provenance/compact-dual-source-ledger.json') == plan['baseline_ledger_sha256']
    manifest_path = V / 'bisector-readouts-checkpoint/manifest.json'
    assert sha(manifest_path) == '11eff6839d7dfbae681817d8f52c3a3098365d59ade887112755bb2737394d70'
    manifest = read(manifest_path)
    assert manifest['status'] == 'passed-canonical-preservation'
    canonical = manifest['canonical_source_sha256']
    assert set(canonical) == {'Concise/BisectorReadouts.lean', 'Concise/PairingPreservingMaps.lean'}
    # The pinned frozen manifest supplies the exact hashes; no manually copied
    # pairing-source digest is substituted for that canonical evidence.
    assert all(current[p] == h for p, h in canonical.items())
    plan['ready'] = True
    plan['pending'] = []
    plan['reviewed_candidate_sha256'] = sha(candidate)
    plan['expected_main_report_sha256'] = args.report_sha256
    plan['expected_checker_sha256'] = args.checker_sha256
    plan['canonical_source_sha256'] = canonical
    plan['canonical_audit_evidence'] = {
        'preserved_path': str(manifest_path.relative_to(R)), 'sha256': sha(manifest_path)}
    destination = 'verification/bisector-readouts-mapping/'
    plan['snapshot_metadata_adjustment'] = adjustment
    plan['metadata_aware_review'] = {'path': destination + 'independent-metadata-review.json',
                                   'sha256': args.metadata_review_sha256}
    plan['review_path'] = destination + 'source-scope.md'
    plan['independent_review']['preserved_path'] = destination + 'source-review.json'
    plan['independent_mapping_review'] = {
        'preserved_path': destination + 'independent-mapping-review.json',
        'sha256': '839614476f8cef9b14be46235d8bcd4be341ab9c61bcf1c81bacb13de85839fb'}
    output.write_text(json.dumps(plan, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'path': str(output), 'sha256': sha(output),
        'status': 'sealed-ready-inputs-requiring-preservation-before-application',
        'preservation_destination': destination,
        'preservation_requirement': 'Preserve all eight reviewed Python helpers plus both independent reviews, candidate/ready plans and source-scope evidence' }, indent=2))


if __name__ == '__main__':
    main()
