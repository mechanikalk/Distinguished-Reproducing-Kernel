"""Check checkpoint pins and recompile the entrypoint using recorded cached imports."""
from pathlib import Path
import hashlib,json,os,subprocess
T=Path(__file__).resolve().parent;R=T.parents[1]
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
d=json.loads((T/'checkpoint.json').read_text())
for row in d['modules']:
 for field in ['source','artifact','build_result']:
  assert sha(row[field])==row[field+'_sha256'],row[field]
for p,h in d['evidence'].items():assert sha(p)==h,p
imports=json.loads((T/'entrypoint-imports.json').read_text())
assert not any(n.startswith(('Mathlib','Drk')) for n in imports['actual_imports'])
entry=next(r for r in d['modules'] if r['module']=='NativeCompleteFoundations')
build=json.loads(Path(entry['build_result']).read_text())
assert sha(L/'bin/lean')==d['compiler_sha256']
env=dict(os.environ);env.pop('LEAN_SRC_PATH',None)
env.update(LEAN_PATH=build['LEAN_PATH'],LEAN_SYSROOT=str(L))
subprocess.run([str(L/'bin/lean'),'-DwarningAsError=true','-R',str(T),entry['source']],cwd=R,env=env,check=True)
print('PASS: all checkpoint pins and Mathlib-free entrypoint checked; cached imports reused.')
