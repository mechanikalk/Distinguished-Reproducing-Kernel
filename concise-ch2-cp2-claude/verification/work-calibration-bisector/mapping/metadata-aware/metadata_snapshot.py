"""Independently check every recorded original file, with visible metadata drift.

Only the seven already-recorded .DS_Store paths are classified as metadata.
The historical expected hashes and original files are never changed. Every
other recorded file still must match its original hash and be a regular file.
"""
from pathlib import Path
import hashlib
import json

SNAPSHOT_SHA256 = 'ffa192908278f143ebfcf524a26bc8a89fa5c6a505dd9c3db7f472734b52512c'
METADATA_PATHS = [
    'Drk/.DS_Store',
    'Drk/Papers/.DS_Store',
    'papers/.DS_Store',
    'papers/no-free-parameters/.DS_Store',
    'papers/no-free-parameters/notes/.DS_Store',
    'papers/no-free-parameters/notes/2026-10-27-selection-explained/.DS_Store',
    'papers/particles-compact-dual/.DS_Store',
]
CLASSIFICATION_SCOPE = (
    'Every recorded non-.DS_Store file remains subject to exact source-hash, existence and symlink checks. '
    'Raw metadata differences are reported separately; no original file or historical snapshot is rewritten.')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def need(condition, message):
    if not condition:
        raise ValueError(message)


def compare(base, expected):
    changed, missing, linked = [], [], []
    for relative, expected_hash in expected.items():
        path = base / relative
        if not path.is_file():
            missing.append(relative)
        elif path.is_symlink():
            linked.append(relative)
        elif sha(path) != expected_hash:
            changed.append(relative)
    return {'files_checked': len(expected), 'changed': changed, 'missing': missing,
            'symlinks': linked, 'unchanged': not (changed or missing or linked)}


def check_original_snapshot(report, root):
    snapshot_path = root / 'provenance/source-snapshot.json'
    need(sha(snapshot_path) == SNAPSHOT_SHA256, 'Historical original snapshot changed')
    snapshot = json.loads(snapshot_path.read_text())
    expected = snapshot['files']
    original = Path(snapshot['source'])
    need(original.resolve() != root.resolve(), 'Original and working-copy roots coincide')
    need(len(expected) == 1830, 'Original1830 snapshot inventory changed')
    metadata = {n: h for n, h in expected.items() if Path(n).name == '.DS_Store'}
    nonmetadata = {n: h for n, h in expected.items() if Path(n).name != '.DS_Store'}
    need(sorted(metadata) == METADATA_PATHS and len(nonmetadata) == 1823,
         'Only the exact seven recorded .DS_Store paths may be classified as metadata')
    # These are fresh independent file/hash observations, not an inference from
    # an earlier passed report or from the changed-path classifier alone.
    raw = compare(original, expected)
    measured = {
        'non_metadata': compare(original, nonmetadata),
        'metadata': compare(original, metadata),
        'metadata_paths': METADATA_PATHS,
        'scope': CLASSIFICATION_SCOPE,
    }
    need(raw == report['original_snapshot'], 'Fresh raw original snapshot differs from the audit report')
    need(measured == report['original_snapshot_classification'],
         'Fresh original snapshot classification differs from the audit report')
    need(measured['non_metadata']['unchanged'], 'A recorded non-metadata original file changed or disappeared')
    copied = {n: h for n, h in expected.items() if n == 'Drk.lean' or n.startswith('Drk/')}
    copied_observation = compare(root, copied)
    need(len(copied) == 461 and copied_observation == report['copied_drk_snapshot'] and
         copied_observation['unchanged'], 'Frozen copied461 Drk snapshot changed')
    need((set(raw['changed']) | set(raw['missing']) | set(raw['symlinks'])) <= set(METADATA_PATHS),
         'Non-metadata original drift was hidden')
    return {'raw': raw, 'classification': measured, 'copied_drk': copied_observation,
            'snapshot_sha256': sha(snapshot_path)}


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
