from pathlib import Path
import hashlib, json, os, subprocess, sys, time
A = Path(__file__).resolve().parent
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
F = A / 'imports'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
def write(name, data):
    p = A / name
    assert not p.exists(), p
    p.write_text(json.dumps(data, indent=2) + '\n')
origins = read(A / 'origins.json')
for p, r in origins.items():
    assert sha(Path(p)) == sha(Path(r['source'])) == r['sha256']
files = [p for p in F.rglob('*') if p.is_file()] + [A/'origins.json', A/'run.py', A/'Audit.lean', L/'bin/lean']
files += list((L/'lib/lean').rglob('*.olean'))
pins = {str(p): sha(p) for p in files}
sidecars = []
for art in [p for p in files if p.suffix == '.olean']:
    for ext in ['.olean.private', '.olean.server', '.ilean', '.ir']:
        p = art.with_suffix(ext)
        r = {'artifact': str(art), 'path': str(p), 'exists': p.is_file()}
        if r['exists']:
            r['sha256'] = sha(p)
            pins[str(p)] = r['sha256']
        sidecars.append(r)
write('sidecars.json', sidecars)
pins[str(A/'sidecars.json')] = sha(A/'sidecars.json')
cmd = [str(L/'bin/lean'), '-DwarningAsError=true', str(A/'Audit.lean')]
write('inputs.json', {'files': pins, 'LEAN_PATH': str(F), 'command': cmd})
start = time.monotonic()
with (A/'output.log').open('x') as log:
    p = subprocess.run(cmd, cwd=A, env={**os.environ, 'LEAN_PATH': str(F)}, stdout=log, stderr=subprocess.STDOUT)
same = all(sha(Path(p)) == h for p,h in pins.items())
origin_same = all(sha(Path(p)) == sha(Path(r['source'])) == r['sha256'] for p,r in origins.items())
sidecar_same = all(Path(r['path']).is_file() == r['exists'] and (not r['exists'] or sha(Path(r['path'])) == r['sha256']) for r in sidecars)
imports = read(A/'imported-modules.json') if (A/'imported-modules.json').exists() else []
resolved, missing = [], []
for n in imports:
    rel = Path(n.replace('.','/')+'.olean')
    q = next((h/rel for h in [F,L/'lib/lean'] if (h/rel).is_file()), None)
    if q is None or str(q) not in pins:
        missing.append(n)
    else:
        resolved.append({'module': n,'artifact':str(q),'sha256':pins[str(q)]})
write('resolved-imports.json', {'rows':resolved,'missing':missing})
bad = [n for n in imports if n.startswith(('Mathlib','Drk'))]
r = {'status':'passed' if p.returncode == 0 and same and origin_same and sidecar_same and not missing and not bad else 'failed',
     'exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(A/'inputs.json'),
     'bound_files_unchanged':same,'origin_files_unchanged':origin_same,'sidecars_unchanged':sidecar_same,
     'all_imports_bound':not missing,'actual_imports':len(imports),'Mathlib_Drk_imports':bad}
write('result.json',r)
print(json.dumps(r),flush=True)
print((A/'output.log').read_text()[-2000:],flush=True)
sys.exit(0 if r['status']=='passed' else 1)
