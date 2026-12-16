from pathlib import Path
D=Path(__file__).resolve().parent
p=D/'metadata_snapshot.py'
s=p.read_text().replace("need(set(raw['changed']) | set(raw['missing']) | set(raw['symlinks']) <= set(METADATA_PATHS),", "need((set(raw['changed']) | set(raw['missing']) | set(raw['symlinks'])) <= set(METADATA_PATHS),")
s += '''

REVIEWED_HELPERS = {
    'metadata_snapshot.py', 'apply_bisector_readouts_mapping.py',
    'checkpoint_common.py', 'finalize_checkpoint.py', 'check_final_freshness.py',
    'documentation.py', 'seal_mapping_plan.py', 'seal_finalization_inputs.py',
}


def check_metadata_review(root, directory, pin):
    review_path = root / pin['path']
    need(sha(review_path) == pin['sha256'], 'Metadata-aware helper review changed')
    review = json.loads(review_path.read_text())
    need(review['status'] == 'metadata-aware-mapping-finalization-review-passed' and
         review['unresolved'] == [], 'Metadata-aware helper review not passed')
    need(set(review['reviewed_sha256']) == REVIEWED_HELPERS, 'Incomplete metadata-aware helper review')
    for name, digest in review['reviewed_sha256'].items():
        need(sha(directory / name) == digest, 'Metadata-aware reviewed helper changed: ' + name)
    return review


def check_metadata_adjustment(report, root, pin, current):
    path = root / pin['path']
    need(sha(path) == pin['sha256'] ==
         'bf0e8ef1ad207b2bb07a10d4b5b0d9db86812e7fb2be6f6d21d4fc11fc0d08e4',
         'Metadata audit adjustment changed')
    record = json.loads(path.read_text())
    need(record['status'] == 'applied-reviewed-metadata-only-audit-adjustment' and
         record['original_files_modified'] is False, 'Unexpected metadata adjustment status')
    need(record['new_checker_sha256'] == report['audit_script_sha256'] and
         record['provenance_snapshot_sha256'] == SNAPSHOT_SHA256 and
         record['current_source_sha256'] == current,
         'Metadata classification audit/source/snapshot lineage differs')
    need(record['recorded_metadata_paths'] == METADATA_PATHS and
         (record['strict_nonmetadata_count'], record['metadata_count']) == (1823, 7),
         'Metadata adjustment scope differs')
    application_path = root / 'verification/work-calibration-bisector/application-result.json'
    need(sha(application_path) == record['old_application_result_sha256'],
         'Historical initial application result changed')
    application = json.loads(application_path.read_text())
    need(application['checker_sha256'] == record['old_checker_sha256'] ==
         '78567c95c40cf303a1317a4c0a2a8ade4ebf2cb8abc8f1a5ad4fc3bdd5f7085d',
         'Initial applied checker is not the historical predecessor')
    review = record['review']
    need(sha(root / review['path']) == review['sha256'] ==
         '16974363681c434dde935f19df99eb3e2968055ba73dbeabbd237c577ef082f0',
         'Independent snapshot-classification review changed')
    return record
'''
p.write_text(s)
p=D/'apply_bisector_readouts_mapping.py';s=p.read_text().replace('from metadata_snapshot import check_original_snapshot','from metadata_snapshot import check_original_snapshot, check_metadata_review, check_metadata_adjustment')
a=s.index("    adjustment = plan['snapshot_metadata_adjustment']")
b=s.index("    require(set(report['axiom_union'])",a)
s=s[:a]+'''    check_metadata_review(ROOT, Path(__file__).resolve().parent, plan['metadata_aware_review'])
    check_metadata_adjustment(report, ROOT, plan['snapshot_metadata_adjustment'], current)
'''+s[b:];p.write_text(s)
p=D/'checkpoint_common.py';s=p.read_text().replace('from metadata_snapshot import check_original_snapshot','from metadata_snapshot import check_original_snapshot, check_metadata_review, check_metadata_adjustment')
a=s.index("    snapshot = read(R / 'provenance/source-snapshot.json')")
b=s.index("    foundation_path =",a)
s=s[:a]+'''    check_metadata_review(R, D, pins['metadata_aware_review'])
    metadata_record = check_metadata_adjustment(report, R, pins['snapshot_metadata_adjustment'], current)
'''+s[b:];p.write_text(s)
p=D/'documentation.py';s=p.read_text();s=s.replace("    result = {}", '''    snapshot = context['original_snapshot']
    classification = context['original_snapshot_classification']
    assert snapshot['files_checked'] == 1830
    assert classification['non_metadata']['files_checked'] == 1823
    assert classification['non_metadata']['unchanged'] is True
    assert classification['metadata']['files_checked'] == 7
    metadata_paths = classification['metadata']['changed'] + classification['metadata']['missing'] + classification['metadata']['symlinks']
    metadata_note = ('The raw original snapshot has recorded Finder metadata drift at ' +
        ', '.join('`' + p + '`' for p in metadata_paths) + '.' if metadata_paths else
        'The raw original snapshot also matches all recorded hashes.')
    snapshot_text = ('All 1,823 recorded nonmetadata original files and all 461 copied Drk records\\n'
        'match their hashes. The seven recorded `.DS_Store` files are checked and\\n'
        'reported separately. ' + metadata_note + '\\n'
        'The historical snapshot hashes and original files were not rewritten.')
    result = {}''')
s=s.replace("        if name == 'README.md':\n", "        if name == 'README.md':\n            text = change(text, 'All 1,830 original snapshot files and all 461 copied Drk source files match\\ntheir hashes.', snapshot_text, name)\n")
s=s.replace("        appendix = NEW_BISECTORS", "        if name == 'docs/foundations-audit.md':\n            text += '\\n' + snapshot_text + '\\n'\n        appendix = NEW_BISECTORS")
p.write_text(s)
p=D/'finalize_checkpoint.py';s=p.read_text().replace("        'documentation_helper_sha256': sha(D / 'documentation.py'),", "        'documentation_helper_sha256': sha(D / 'documentation.py'),\n        'snapshot_helper_sha256': sha(D / 'metadata_snapshot.py'),\n        'metadata_aware_review': deepcopy(pins['metadata_aware_review']),")
p.write_text(s)
p=D/'check_final_freshness.py';s=p.read_text().replace("         rec['snapshot_metadata_adjustment'] == pins['snapshot_metadata_adjustment'],", "         rec['snapshot_metadata_adjustment'] == pins['snapshot_metadata_adjustment'] and\n         rec['metadata_aware_review'] == pins['metadata_aware_review'],")
s=s.replace("                      ('documentation_helper_sha256', D / 'documentation.py'),", "                      ('documentation_helper_sha256', D / 'documentation.py'),\n                      ('snapshot_helper_sha256', D / 'metadata_snapshot.py'),")
s=s.replace("        'snapshot_metadata_adjustment': pins['snapshot_metadata_adjustment'],", "        'snapshot_metadata_adjustment': pins['snapshot_metadata_adjustment'],\n        'snapshot_helper_sha256': sha(D / 'metadata_snapshot.py'),\n        'metadata_aware_review': pins['metadata_aware_review'],")
p.write_text(s)
