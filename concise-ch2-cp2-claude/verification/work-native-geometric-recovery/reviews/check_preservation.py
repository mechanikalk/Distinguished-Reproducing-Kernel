"""Recheck inherited snapshot, checkpoint, and independent review in place.

Only the new preservation report is written. No old builder or emitter runs.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

W = Path(__file__).resolve().parents[1]
R = W.parents[1]
V = W.parent / 'work-native-complete-foundations'
pins = {}
checks = 0


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def bind(path, expected=None):
    global checks
    p = Path(path)
    assert p.is_absolute() and p.is_file(), p
    current = digest(p)
    checks += 1
    assert expected is None or expected == current, (p, expected, current)
    assert pins.get(str(p), current) == current, p
    pins[str(p)] = current
    return current


def verified(path, expected):
    bind(path, expected)
    return json.loads(path.read_text())


cp = V / 'checkpoint.json'
pp = V / 'reviews/preservation.json'
rp = V / 'reviews/checkpoint-review.json'
prior = verified(cp, '2a1bdd7bcd8a9ad969f08c4d355f7f2cd87299fb72465e187a95e452aae6c9f2')
pr = verified(pp, 'd9e4c52f804fab9e7740366d7f4c88a976a09d64a59ad0706acd6c1e4d5097a4')
review = verified(rp, 'd8488540e7819c8a6c1ae4c231797cb2b4932746f231f59b7ce88e98023f5490')
assert prior['evidence'][str(pp)] == pins[str(pp)]
assert review['checkpoint_sha256'] == pins[str(cp)]
assert review['status'] == 'independent-bounded-checkpoint-scope-review-passed'
assert pr['status'] == 'preservation-checks-passed'
assert review['unresolved'] == pr['unresolved'] == []
assert len(pr['reviewed_files']) == pr['distinct_current_file_pins'] == 6471
assert len(prior['modules']) == review['verification']['strict_modules'] == 22
assert len(prior['evidence']) == review['verification']['checkpoint_evidence'] == 92
for path, expected in pr['reviewed_files'].items():
    bind(path, expected)
for row in prior['modules']:
    for field in ['source', 'artifact', 'build_result']:
        bind(row[field], row[field + '_sha256'])
for path, expected in prior['evidence'].items():
    bind(path, expected)
for path, expected in review['reviewed_files'].items():
    bind(path, expected)
assert str(R / 'README.md') in prior['evidence']
sp = R / 'provenance/source-snapshot.json'
snap = verified(sp, pr['reviewed_files'][str(sp)])
source = Path(snap['source'])
assert source.is_absolute()
diffs = []
for rel, expected in snap['files'].items():
    assert not Path(rel).is_absolute() and '..' not in Path(rel).parts
    current = bind(source / rel)
    if current != expected:
        diffs.append({'relative_path': rel, 'expected': expected, 'actual': current})
assert len(snap['files']) == 1830
assert diffs == pr['known_metadata_differences'] == review['preservation_evidence']['known_metadata_differences']
assert len(diffs) == 1 and diffs[0]['relative_path'] == 'papers/no-free-parameters/.DS_Store'
bind(Path(__file__).resolve())
report = {
    'status': 'preservation-checks-passed',
    'time_utc': datetime.now(timezone.utc).isoformat(),
    'unresolved': [],
    'original_written': False,
    'original_snapshot_files_compared': len(snap['files']),
    'known_metadata_differences': diffs,
    'all_original_nonmetadata_snapshot_files_unchanged': True,
    'top_level_README_unchanged': True,
    'prior_V_modules_preserved': len(prior['modules']),
    'prior_V_evidence_files_preserved': len(prior['evidence']),
    'prior_V_independent_review_files_rehashed': len(review['reviewed_files']),
    'prior_V_checkpoint_sha256': pins[str(cp)],
    'prior_V_preservation_sha256': pins[str(pp)],
    'prior_V_independent_review_sha256': pins[str(rp)],
    'inherited_prior_preservation_files_rehashed': len(pr['reviewed_files']),
    'hash_comparisons': checks,
    'distinct_current_file_pins': len(pins),
    'reviewed_files': dict(sorted(pins.items())),
    'scope': 'Authenticated the three prior records, rehashed all inherited preservation entries, '
             'all prior module source, artifact and result entries, all checkpoint evidence and '
             'all independent review pins. Recomputed the original snapshot deviations. '
             'The scope excludes files outside the manifests. No old build or emitter was invoked.'
}
out = W / 'reviews/preservation.json'
with out.open('x') as handle:
    json.dump(report, handle, indent=2)
    handle.write('\n')
print(json.dumps({'status': report['status'], 'rehashed': checks, 'distinct': len(pins),
                  'review_files': len(review['reviewed_files']), 'sha256': digest(out)}))
