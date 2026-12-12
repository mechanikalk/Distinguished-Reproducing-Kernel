from pathlib import Path
D=Path(__file__).resolve().parent
p=D/'seal_mapping_plan.py';s=p.read_text()
s=s.replace('import json\n', 'import json\nfrom metadata_snapshot import check_original_snapshot, check_metadata_adjustment, check_metadata_review\n')
s=s.replace("    parser.add_argument('--checker-sha256', required=True)", "    parser.add_argument('--checker-sha256', required=True)\n    parser.add_argument('--metadata-review-sha256', required=True)")
s=s.replace("    args = parser.parse_args()", "    args = parser.parse_args()\n    review_path = D / 'independent-metadata-review.json'\n    review_pin = {'path': str(review_path.relative_to(R)), 'sha256': args.metadata_review_sha256}\n    check_metadata_review(R, D, review_pin)")
s=s.replace("    assert len(current) == 111 and current == report['source_sha256']", "    assert len(current) == 111 and current == report['source_sha256']\n    check_original_snapshot(report, R)\n    adjustment_path = D.parents[1] / 'metadata-audit-adjustment.json'\n    adjustment = {'path': str(adjustment_path.relative_to(R)), 'sha256': sha(adjustment_path)}\n    check_metadata_adjustment(report, R, adjustment, current)")
a=s.index('    assert canonical == {')
b=s.index('    assert all(current[p] == h',a)
s=s[:a]+'''    assert set(canonical) == {'Concise/BisectorReadouts.lean', 'Concise/PairingPreservingMaps.lean'}
    # The pinned frozen manifest supplies the exact hashes; no manually copied
    # pairing-source digest is substituted for that canonical evidence.
'''+s[b:]
s=s.replace("    destination = 'verification/bisector-readouts-mapping/'", "    destination = 'verification/bisector-readouts-mapping/'\n    plan['snapshot_metadata_adjustment'] = adjustment\n    plan['metadata_aware_review'] = {'path': destination + 'independent-metadata-review.json',\n                                   'sha256': args.metadata_review_sha256}")
s=s.replace("        'preservation_destination': destination", "        'preservation_destination': destination,\n        'preservation_requirement': 'Preserve all eight reviewed Python helpers plus both independent reviews, candidate/ready plans and source-scope evidence' ")
p.write_text(s)
p=D/'seal_finalization_inputs.py';s=p.read_text().replace('import hashlib\n','import hashlib\nimport argparse\n').replace('import json\n','import json\nfrom metadata_snapshot import check_original_snapshot, check_metadata_adjustment, check_metadata_review\n')
s=s.replace('Q = D.parent', 'Q = D.parents[1]')
s=s.replace("def main():\n    output", "def main():\n    parser = argparse.ArgumentParser(description=__doc__)\n    parser.add_argument('--metadata-review-sha256', required=True)\n    args = parser.parse_args()\n    review_path = D / 'independent-metadata-review.json'\n    review_pin = {'path': str(review_path.relative_to(R)), 'sha256': args.metadata_review_sha256}\n    check_metadata_review(R, D, review_pin)\n    output")
s=s.replace("assert all(sha(D / name) == digest for name, digest in peer['reviewed_sha256'].items())", "assert all(sha(D.parent / name) == digest for name, digest in peer['reviewed_sha256'].items())")
s=s.replace("    assert len(current) == 111 and current == report['source_sha256']", "    assert len(current) == 111 and current == report['source_sha256']\n    assert sha(R / 'scripts/check_concise.py') == report['audit_script_sha256']\n    check_original_snapshot(report, R)\n    adjustment_path = Q / 'metadata-audit-adjustment.json'\n    adjustment = {'path': str(adjustment_path.relative_to(R)), 'sha256': sha(adjustment_path)}\n    check_metadata_adjustment(report, R, adjustment, current)")
s=s.replace("        'audit_helpers_sha256': report['audit_helpers_sha256'],", "        'audit_helpers_sha256': report['audit_helpers_sha256'],\n        'snapshot_metadata_adjustment': adjustment, 'metadata_aware_review': review_pin,")
s=s.replace("            {'path': str(peer_path.relative_to(R)), 'sha256': sha(peer_path)}],", "            {'path': str(peer_path.relative_to(R)), 'sha256': sha(peer_path)},\n            review_pin, adjustment,\n            {'path': str((D / 'metadata_snapshot.py').relative_to(R)), 'sha256': sha(D / 'metadata_snapshot.py')}],")
p.write_text(s)
