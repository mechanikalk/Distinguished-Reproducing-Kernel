"""Audit one raw guard diagnostic module, binding imported artifacts and sidecars."""
from pathlib import Path
import hashlib, json, os, subprocess, time, sys
A = Path(__file__).resolve().parent
D = A.parent
B = D / 'diagnostic-build-1'
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def write(p, value):
    assert not p.exists(), p
    p.write_text(json.dumps(value, indent=2) + '\n')
build = read(B / 'result.json')
assert build['exit_code'] == 0 and build['bound_inputs_unchanged']
assert build['inputs_sha256'] == sha(B / 'inputs.json')
source = D / 'NativeJointHalvingGuardDiagnostic.lean'
assert sha(source) == build['source_sha256']
assert sha(source.with_suffix('.olean')) == build['artifact_sha256']
pins = read(B / 'inputs.json')['files'].copy()
for p in [source, source.with_suffix('.olean'), A / 'Audit.lean', A / 'run.py',
          A / 'collector-provenance.json', *B.iterdir()]:
    if p.is_file():
        pins[str(p)] = sha(p)
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
for p in sorted((L / 'lib/lean').rglob('*.olean')):
    pins[str(p)] = sha(p)
pins[str(L / 'src/lean/Lean/Environment.lean')] = sha(L / 'src/lean/Lean/Environment.lean')
sidecars = []
for art in sorted(Path(p) for p in pins if p.endswith('.olean')):
    for ext in ['.olean.private', '.olean.server', '.ilean', '.ir']:
        p = art.with_suffix(ext)
        r = {'artifact': str(art), 'path': str(p), 'exists': p.is_file()}
        if r['exists']:
            r['sha256'] = sha(p)
            pins[str(p)] = r['sha256']
        sidecars.append(r)
write(A / 'import-sidecars.json', sidecars)
pins[str(A / 'import-sidecars.json')] = sha(A / 'import-sidecars.json')
assert all(sha(Path(p)) == h for p, h in pins.items())
lp = (B / 'LEAN_PATH').read_text().strip() + ':' + str(L / 'lib/lean')
cmd = [build['command'][0], '-DwarningAsError=true', '-s', '65536', str(A / 'Audit.lean')]
write(A / 'inputs.json', {'files': pins, 'command': cmd, 'LEAN_PATH': lp,
    'scope': 'One exact diagnostic module. Complete type/body union graph, builtin/memo axiom equality; all visible primaries and four sidecar locations bound before audit. Actual imports resolved afterward.'})
start = time.monotonic()
with (A / 'output.log').open('x') as log:
    p = subprocess.run(cmd, cwd=D, env={**os.environ, 'LEAN_PATH': lp},
                       stdout=log, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in pins.items())
sidecars_unchanged = all(Path(r['path']).is_file() == r['exists'] and
    (not r['exists'] or sha(Path(r['path'])) == r['sha256']) for r in sidecars)
actual = read(A / 'imported-modules.json') if (A / 'imported-modules.json').exists() else []
resolved, missing = [], []
for name in actual:
    rel = Path(name.replace('.', '/') + '.olean')
    q = next((Path(home) / rel for home in lp.split(':') if (Path(home) / rel).is_file()), None)
    if q is None or str(q) not in pins:
        missing.append({'module': name, 'artifact': str(q)})
    else:
        resolved.append({'module': name, 'artifact': str(q), 'sha256': pins[str(q)]})
write(A / 'resolved-import-artifacts.json', {'rows': resolved, 'missing': missing})
actual_paths = {r['artifact'] for r in resolved}
actual_sidecars = [r for r in sidecars if r['artifact'] in actual_paths]
r = {'status': 'passed' if p.returncode == 0 and unchanged and sidecars_unchanged and not missing else 'failed',
     'exit_code': p.returncode, 'seconds': time.monotonic() - start,
     'inputs_sha256': sha(A / 'inputs.json'), 'command': cmd,
     'bound_sources_artifacts_unchanged': unchanged,
     'all_actual_import_artifacts_bound': not missing,
     'actual_imported_modules': len(resolved),
     'all_import_sidecars_presence_and_hashes_unchanged': sidecars_unchanged,
     'actual_import_sidecar_present_count': sum(r['exists'] for r in actual_sidecars),
     'actual_import_sidecar_absent_count': sum(not r['exists'] for r in actual_sidecars)}
write(A / 'result.json', r)
print(json.dumps(r), flush=True)
print((A / 'output.log').read_text()[-3000:], flush=True)
sys.exit(0 if r['status'] == 'passed' else 1)
