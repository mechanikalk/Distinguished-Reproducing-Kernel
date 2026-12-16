from pathlib import Path
import hashlib, json, os, subprocess, time, sys
A = Path(__file__).resolve().parent
D = A.parent
B = D / 'meaning-build-1'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
assert not (A / 'inputs.json').exists()
source = D / 'NativeJointQuarterTurnMeaning.lean'
artifact = source.with_suffix('.olean')
build = read(B / 'result.json')
assert build['exit_code'] == 0 and build['bound_inputs_unchanged']
assert sha(source) == build['source_sha256']
assert sha(artifact) == build['artifact_sha256']
files = {}
for p, h in read(B / 'inputs.json')['files'].items():
    assert sha(Path(p)) == h, p
    files[p] = h
for p in [source, artifact, D / 'source-cohort.json', A / 'Audit.lean',
          A / 'run.py', A / 'collector-provenance.json', *B.iterdir(), *(D / 'raw-build-1').iterdir()]:
    if p.is_file():
        files[str(p)] = sha(p)
lp = (B / 'LEAN_PATH').read_text().strip()
cmd = ['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
       '-DwarningAsError=true', str(A / 'Audit.lean')]
(A / 'inputs.json').write_text(json.dumps({
    'files': files, 'command': cmd, 'LEAN_PATH': lp,
    'scope': 'Exact two-module raw quarter-turn/meaning ownership, complete type/body graph and builtin/memo axioms; actual fixed raw certificates allowed only in corresponding concrete corollaries.'
}, indent=2) + '\n')
start = time.monotonic()
with (A / 'output.log').open('x') as f:
    p = subprocess.run(cmd, cwd=D, env={**os.environ, 'LEAN_PATH': lp},
                       stdout=f, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(path)) == h for path, h in files.items())
actual = read(A / 'imported-modules.json') if (A / 'imported-modules.json').exists() else []
resolved, missing = [], []
for n in actual:
    rel = Path(n.replace('.', '/') + '.olean')
    q = next((Path(home) / rel for home in lp.split(':') if (Path(home) / rel).is_file()), None)
    if q is None or str(q) not in files:
        missing.append({'module': n, 'artifact': str(q)})
    else:
        resolved.append({'module': n, 'artifact': str(q), 'sha256': files[str(q)]})
(A / 'resolved-import-artifacts.json').write_text(json.dumps({'rows': resolved, 'missing': missing}, indent=2) + '\n')
r = {'status': 'passed' if p.returncode == 0 and unchanged and not missing else 'failed',
     'exit_code': p.returncode, 'seconds': time.monotonic() - start,
     'inputs_sha256': sha(A / 'inputs.json'), 'command': cmd,
     'bound_sources_artifacts_unchanged': unchanged,
     'all_actual_import_artifacts_bound': not missing,
     'actual_imported_modules': len(actual)}
(A / 'result.json').write_text(json.dumps(r, indent=2) + '\n')
print(json.dumps(r), flush=True)
print((A / 'output.log').read_text()[-12000:], flush=True)
sys.exit(0 if r['status'] == 'passed' else 1)
