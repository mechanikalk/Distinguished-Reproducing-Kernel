"""Check finalized checkpoint freshness after preserving future-only evidence."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
V = R / 'verification'
D = Path('/private/tmp/CH2BisectorFrameRoot')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())

rp = V / 'concise-audit.json'
report_hash = '5af9a20e0cea92adfb916825d4ade969dbae3144ab30e2d12fba01a35fbdbdee'
assert sha(rp) == report_hash
report = read(rp)
assert report['status'] == 'passed'
sources = {str(p.relative_to(R)): sha(p) for p in [R / 'Concise.lean', *sorted((R / 'Concise').rglob('*.lean'))]}
assert sources == report['source_sha256'] and len(sources) == 106
assert sha(R / 'scripts/check_concise.py') == report['audit_script_sha256']
for p, h in report['audit_helpers_sha256'].items():
    assert sha(R / p) == h, p
review_path = V / 'integration-scope-frame-bisector-final-state-review.json'
assert sha(review_path) == '96aba0387d8fe161bfbb9ee79a5195be6d9500f201acbe938003f88fada30896'
review = read(review_path)
assert review['status'] == 'independent-read-only-final-state-review-passed'
for p, h in review['evidence_sha256'].items():
    assert sha(R / p) == h, p
rec = read(V / 'integration-scope-frame-bisector-reconciliation.json')
for p, h in rec['documentation_sha256'].items():
    assert sha(R / p) == h, p
snapshot = read(R / 'provenance/source-snapshot.json')
for p, h in snapshot['files'].items():
    assert sha(Path(snapshot['source']) / p) == h, p
    if p == 'Drk.lean' or p.startswith('Drk/'):
        assert sha(R / p) == h, p
stages = read(V / 'staged-drafts.json')
assert len(stages) == 84
for row in stages:
    assert sha(R / row['path']) == row['sha256']
    successor = row['integrated_successor']
    assert successor['report_sha256'] == report_hash
    assert sources[successor['path']] == successor['source_sha256']
links = []
for p in sorted(V.glob('integration-*.json')):
    data = read(p)
    if isinstance(data, dict) and 'main_integration_audit' in data:
        link = data['main_integration_audit']
        assert link['report_sha256'] == report_hash
        for source, h in link['source_sha256'].items():
            assert sources[source] == h
        links.append(str(p.relative_to(R)))
assert len(links) == 36
future_path = V / 'scope-frame-bisector-future-index/future-checkpoint-index.json'
assert sha(future_path) == '6d76e78e2817859e3264c87e3e8493d9b2de79fb7b41de69d927da29f4d3a96d'
future = read(future_path)
assert future['status'] == 'future-package-relocation-and-manifest-check-passed'
assert future['context_main_report_sha256'] == report_hash
assert len(future['packages']) == 4 and future['unique_relocated_files_checked'] == 176
for package in future['packages']:
    assert not package['current_main_or_stage_promotion']
    assert sha(R / package['manifest']) == package['manifest_sha256']
    assert sha(R / package['relocation']) == package['relocation_sha256']
    for row in read(R / package['relocation'])['files']:
        assert sha(R / row['path']) == row['sha256']
assert sha(rp) == report_hash
assert all(sha(R / p) == h for p, h in sources.items())
result = {
    'status': 'passed',
    'time_utc': datetime.now(timezone.utc).isoformat(),
    'scope': 'Read-only hash and linkage freshness after future-only preservation; no Lean build or proof audit rerun.',
    'goal_status': 'active',
    'main_report_sha256': report_hash,
    'final_state_review_sha256': sha(review_path),
    'source_files': len(sources),
    'original_snapshot_files': len(snapshot['files']),
    'staged_integrated': len(stages),
    'linked_manifests': len(links),
    'future_packages': len(future['packages']),
    'future_relocated_files_checked': future['unique_relocated_files_checked'],
    'future_index_sha256': sha(future_path),
    'script_sha256': sha(Path(__file__)),
}
output = D / 'final-no-drift.json'
assert not output.exists()
output.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
