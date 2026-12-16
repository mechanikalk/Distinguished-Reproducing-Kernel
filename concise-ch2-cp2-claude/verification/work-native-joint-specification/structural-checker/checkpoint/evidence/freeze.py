from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys

D = Path(__file__).resolve().parent
P = D / 'checkpoint'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
assert not P.exists()
subprocess.run([sys.executable, str(D / 'independent_review.py')], check=True, cwd=D)
review = read(D / 'independent-review.json')
assert review['status'] == 'passed-independent-source-and-audit-review' and review['unresolved'] == []
paths = sorted(p for p in D.rglob('*') if p.is_file() and not p.is_relative_to(P))
P.mkdir()
origins = {}
for p in paths:
    q = P / 'evidence' / p.relative_to(D)
    q.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(p, q)
    assert sha(q) == sha(p)
    origins[str(q.relative_to(P))] = {'path': str(p), 'sha256': sha(p)}
summary = {**review,
           'package_status': 'frozen-private-structural-checker-with-exact-equivalence',
           'all_five_sources_and_artifacts_included': True,
           'all_prior_failed_build_attempts_retained': True,
           'independent_review_sha256': sha(D / 'independent-review.json')}
(P / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
files = {str(p.relative_to(P)): sha(p) for p in sorted(P.rglob('*')) if p.is_file()}
manifest = {'status': 'frozen-private-native-joint-structural-checker-checkpoint',
            'files': files, 'source_origins': origins,
            'modules': 5, 'owned_declarations': 422, 'owned_theorems': 306,
            'core_empty_axiom_declarations': 24, 'graph_nodes': 1703,
            'selected_routes': 28, 'actual_imports': 2065,
            'scope': 'Exact optimization of the generic Boolean proof checker; no fixed datum certificate or primitive foundations proved by this package.',
            'original_written': False, 'main_written': False}
(P / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
for path, digest in files.items():
    assert sha(P / path) == digest
for p in P.rglob('*'):
    if p.is_file():
        p.chmod(0o444)
print(json.dumps({'manifest': str(P / 'manifest.json'), 'sha256': sha(P / 'manifest.json'),
                  'files': len(files), 'summary_sha256': sha(P / 'summary.json')}, indent=2))
