"""Freeze the reviewed closed operator certificate without changing its inputs."""
from pathlib import Path
import hashlib, json, shutil, sys
D = Path(__file__).resolve().parent
A = D / 'audit'
Q = D / 'checkpoint'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
assert not Q.exists()
reviews = [D / 'reviews/structural-source-review.json', D / 'reviews' / sys.argv[1]]
for p in reviews:
    assert p.parent == D / 'reviews'
    v = read(p)
    assert v['status'] in {'passed', 'independent-audit-review-passed'} and not v.get('unresolved', [])
    pins = v.get('reviewed_files', v.get('reviewed_sha256', {}))
    assert pins
    for name, h in pins.items():
        assert sha(Path(name)) == h, name
result = read(A / 'result.json')
summary = read(A / 'summary.json')
assert result['status'] == summary['status'] == 'passed'
assert summary['owned_count'] == 19 and summary['owned_theorems'] == 7
assert summary['all_raw_owners_axiom_free'] and summary['arbitrary_boundary_fixed_independent']
assert summary['audit_result_sha256'] == sha(A / 'result.json')
assert result['inputs_sha256'] == sha(A / 'inputs.json')
assert result['all_import_sidecars_presence_and_hashes_unchanged']
for p, h in read(A / 'inputs.json')['files'].items():
    assert sha(Path(p)) == h, p
for row in read(A / 'import-sidecars.json'):
    p = Path(row['path'])
    assert p.is_file() == row['exists']
    if row['exists']:
        assert sha(p) == row['sha256']
for module, build in [('NativeJointOperatorCertificate', 'raw-build-1'),
                      ('NativeJointOperatorMeaning', 'meaning-build-1')]:
    r = read(D / build / 'result.json')
    assert r['exit_code'] == 0 and r['bound_inputs_unchanged']
    assert r['source_sha256'] == sha(D / (module + '.lean'))
    assert r['artifact_sha256'] == sha(D / (module + '.olean'))
    assert r['inputs_sha256'] == sha(D / build / 'inputs.json')
files = [p for p in D.rglob('*') if p.is_file() and '__pycache__' not in p.parts]
Q.mkdir()
origins = {}
for p in sorted(files):
    rel = p.relative_to(D)
    target = Q / rel
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(p, target)
    assert sha(p) == sha(target)
    origins[str(rel)] = {'path': str(p), 'sha256': sha(p)}
(Q / 'summary.json').write_text(json.dumps({**summary,
    'independent_reviews': {str(p.relative_to(D)): sha(p) for p in reviews},
    'external_dependencies': 'Sources, primary artifacts and present/absent sidecars are bound by hashes; external libraries are not copied.'}, indent=2) + '\n')
pins = {str(p.relative_to(Q)): sha(p) for p in sorted(Q.rglob('*')) if p.is_file()}
manifest = {'status': 'frozen-closed-additive-operator-existence', 'files': pins,
    'source_origins': origins, 'scope': summary['scope'], 'limits': summary['limits'],
    'main_written': False, 'original_written': False}
(Q / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
assert all(sha(Q / p) == h for p, h in pins.items())
print(json.dumps({'manifest': str(Q / 'manifest.json'), 'sha256': sha(Q / 'manifest.json'),
                  'files': len(pins)}))
