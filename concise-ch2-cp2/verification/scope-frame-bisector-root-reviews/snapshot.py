from pathlib import Path
import hashlib
import json
import shutil

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
B = Path('/private/tmp/CH2BisectorFrameBaseline')
T = Path(__file__).parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
report_path = R / 'verification/concise-audit.json'
assert sha(report_path) == '3e88dbaa483d5fc76d3a123441aa0f1bf46e45a907bcfa3b2fc7f45638f03379'
report = json.loads(report_path.read_text())
assert report['status'] == 'passed' and len(report['source_sha256']) == 102
review = json.loads((R / 'verification/integration-domain-frame-final-state-review.json').read_text())
assert review['status'] == 'independent-read-only-final-state-review-passed'
assert all(sha(R/p) == h for p, h in review['evidence_sha256'].items())
assert all(sha(R/p) == h for p, h in report['source_sha256'].items())
assert all(sha(R/p) == h for p, h in review['manifest_current_links'].items())
paths = set(report['source_sha256']) | set(review['evidence_sha256']) | set(review['manifest_current_links'])
paths |= {'scripts/check_concise.py', 'scripts/check_source_ledger.py', 'scripts/export_concise_dependencies.lean',
    'verification/foundation-core-audit.json', 'verification/integration-domain-frame-final-state-review.json',
    'verification/domain-frame-future-checkpoint-index.json', 'README.md', 'docs/foundations-audit.md',
    'docs/concise-obligations.md', 'docs/compact-dual-source-ledger.md', 'docs/next-algebraic-mappings.md',
    'provenance/source-snapshot.json'}
paths |= set(report['audit_helpers_sha256'])
paths.discard('scripts/export_concise_dependencies.lean')
files = {}
for name in sorted(paths):
    src, dst = R/name, B/name
    assert src.is_file() and not src.is_symlink(), name
    digest = sha(src)
    if dst.exists():
        assert sha(dst) == digest, name
    else:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src,dst)
    files[name] = digest
manifest = {'status':'verified-physical-baseline', 'root':str(R), 'files':files,
    'canonical_source_count':102, 'public_theorems':2661, 'owned_declarations':3928,
    'main_report_sha256':sha(report_path), 'main_linked_manifests':33,
    'stages':80, 'ledger_whole':32,'ledger_components':133,'ledger_corrections':3,
    'previous_goal_turn':'progress', 'compiled_artifacts_included':False}
text = json.dumps(manifest,indent=2)+'\n'
mp = B/'manifest.json'
if mp.exists():
    assert mp.read_text() == text
else:
    mp.write_text(text)
out = {'manifest':str(mp),'sha256':sha(mp),'main_report_sha256':sha(report_path),'files':len(files)}
(T/'baseline.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
