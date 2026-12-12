"""Repeat the exact raw audit with present and absent import sidecars bound."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time

A = Path(__file__).resolve().parent
B = A.parent / 'final-raw-audit-2'
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def write(p, value):
    assert not p.exists(), p
    p.write_text(json.dumps(value, indent=2) + '\n')

assert not (A / 'inputs.json').exists()
old = read(B / 'result.json')
assert old['status'] == 'passed'
inputs = read(B / 'inputs.json')
pins = inputs['files'].copy()
for p in [B / 'result.json', B / 'inputs.json', B / 'resolved-import-artifacts.json',
          A / 'run.py', A / 'Audit.lean', A / 'preparation.json', A / 'source-cohort.json',
          A / 'check_routes.py']:
    pins[str(p)] = sha(p)
prior = read(B / 'resolved-import-artifacts.json')
assert not prior['missing']
sidecars = []
for row in prior['rows']:
    for ext in ['.olean.private', '.olean.server', '.ilean', '.ir']:
        p = Path(row['artifact']).with_suffix(ext)
        r = {'module': row['module'], 'path': str(p), 'exists': p.is_file()}
        if r['exists']:
            r['sha256'] = sha(p)
            pins[str(p)] = r['sha256']
        sidecars.append(r)
write(A / 'import-sidecars.json', sidecars)
pins[str(A / 'import-sidecars.json')] = sha(A / 'import-sidecars.json')
assert all(sha(Path(p)) == h for p, h in pins.items())
cmd = [inputs['command'][0], '-DwarningAsError=true', str(A / 'Audit.lean')]
write(A / 'inputs.json', {'files': pins, 'command': cmd, 'LEAN_PATH': inputs['LEAN_PATH'],
    'modules': inputs['modules'], 'scope': 'Same four raw owners and collector as audit-2; all actual primary artifacts plus present and absent .olean.private/.server/.ilean/.ir sidecars bound.'})
start = time.monotonic()
with (A / 'output.log').open('x') as log:
    p = subprocess.run(cmd, cwd=A, env={**os.environ, 'LEAN_PATH': inputs['LEAN_PATH']},
                       stdout=log, stderr=subprocess.STDOUT)
unchanged = all(sha(Path(p)) == h for p, h in pins.items())
sidecars_unchanged = all(Path(r['path']).is_file() == r['exists'] and
    (not r['exists'] or sha(Path(r['path'])) == r['sha256']) for r in sidecars)
names = ['imported-modules.json', 'compiled-inventory.json', 'owned-expression-fingerprints.json',
         'full-graph.json', 'owned-axioms.json', 'owned-progress.json']
comparisons = {n: {'previous_sha256': sha(B / n),
                  'current_sha256': sha(A / n) if (A / n).exists() else None} for n in names}
identical = all(r['previous_sha256'] == r['current_sha256'] for r in comparisons.values())
write(A / 'audit2-comparison.json', comparisons)
prep = read(A / 'preparation.json')
origins_unchanged = all(sha(Path(r['path'])) == r['sha256'] for r in prep['source_origins'].values())
write(A / 'resolved-import-artifacts.json', prior)
r = {'status': 'passed' if p.returncode == 0 and unchanged and sidecars_unchanged and identical and origins_unchanged else 'failed',
     'exit_code': p.returncode, 'seconds': time.monotonic() - start,
     'inputs_sha256': sha(A / 'inputs.json'), 'command': cmd,
     'bound_files_unchanged': unchanged, 'original_sources_artifacts_unchanged': origins_unchanged,
     'all_imported_primary_artifacts_bound': identical and not prior['missing'],
     'actual_imported_modules': len(prior['rows']),
     'mathlib_or_drk_modules': [r['module'] for r in prior['rows'] if r['module'].startswith(('Mathlib','Drk'))],
     'all_import_sidecars_presence_and_hashes_unchanged': sidecars_unchanged,
     'import_sidecar_present_count': sum(r['exists'] for r in sidecars),
     'import_sidecar_absent_count': sum(not r['exists'] for r in sidecars),
     'audit2_exports_byte_identical': identical}
write(A / 'result.json', r)
print(json.dumps(r), flush=True)
print((A / 'output.log').read_text()[-3000:], flush=True)
sys.exit(0 if r['status'] == 'passed' else 1)
