from pathlib import Path
import json,hashlib,os,subprocess,time,sys
A=Path(__file__).resolve().parent;D=A.parent;L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());write=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
assert not (A/'inputs.json').exists()
lp=(D/'reflection-meaning-build-2/LEAN_PATH').read_text().strip();roots=[Path(p) for p in lp.split(':')]+[L/'lib/lean'];assert all('/physics/fpl/v2' not in str(p) for p in roots)
cmd=[str(L/'bin/lean'),'-DwarningAsError=true','-s','262144']
with (A/'probe.log').open('x') as f:p=subprocess.run(cmd+[str(A/'Probe.lean')],cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
assert p.returncode==0
files={};modules=[];sidecars=[]
for n in read(A/'probe-imports.json'):
 rel=Path(n.replace('.','/')+'.olean');p=next((r/rel for r in roots if (r/rel).exists()),None);assert p,n
 files[str(p)]=sha(p);row={'module':n,'artifact':str(p),'sha256':sha(p)}
 sources=[p.with_suffix('.lean'),Path(str(p).replace('/.lake/build/lib/lean/','/')).with_suffix('.lean')]
 if p.is_relative_to(L/'lib/lean'):sources.append(L/'src/lean'/rel.with_suffix('.lean'))
 src=next((q for q in sources if q.exists()),None)
 if src:files[str(src)]=sha(src);row['source']=str(src);row['source_sha256']=sha(src)
 modules.append(row)
 for ext in ['.olean.private','.olean.server','.ilean','.ir']:
  q=p.with_suffix(ext);e={'module':n,'path':str(q),'exists':q.exists()}
  if q.exists():files[str(q)]=sha(q);e['sha256']=sha(q)
  sidecars.append(e)
for mod,build in [('NativeJointOperatorScalarsCore','core-build-3'),('NativeJointOperatorScalarsQuotient','quotient-build-1'),('NativeJointOperatorScalarsCounterexample','counterexample-build-1'),('NativeJointOperatorScalarsMeaning','meaning-build-2'),('NativeJointOperatorReflectionCore','reflection-core-build-2'),('NativeJointOperatorReflectionQuotient','reflection-quotient-build-1'),('NativeJointOperatorReflectionMeaning','reflection-meaning-build-2'),('NativeJointOperatorFieldBoundary','field-boundary-build-2')]:
 b=D/build;r=read(b/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged'];assert sha(D/(mod+'.lean'))==r['source_sha256'];assert sha(D/(mod+'.olean'))==r['artifact_sha256']
 for p in b.iterdir():
  if p.is_file():files[str(p)]=sha(p)
for p in [A/'Audit.lean',A/'Probe.lean',A/'run.py',L/'bin/lean']:files[str(p)]=sha(p)
write(A/'resolved-imports.json',modules);write(A/'import-sidecars.json',sidecars)
for p in [A/'resolved-imports.json',A/'import-sidecars.json']:files[str(p)]=sha(p)
write(A/'inputs.json',{'files':files,'LEAN_PATH':lp,'command':cmd+[str(A/'Audit.lean')]})
t=time.monotonic()
with (A/'output.log').open('x') as f:p=subprocess.run(cmd+[str(A/'Audit.lean')],cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(n))==h for n,h in files.items());side_unchanged=all(Path(e['path']).exists()==e['exists'] and (not e['exists'] or sha(Path(e['path']))==e['sha256']) for e in sidecars)
actual=read(A/'imported-modules.json') if (A/'imported-modules.json').exists() else []
r={'status':'passed' if p.returncode==0 and unchanged and side_unchanged and set(actual)=={m['module'] for m in modules} else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-t,'inputs_sha256':sha(A/'inputs.json'),'all_bound_files_unchanged':unchanged,'sidecar_hashes_and_absences_unchanged':side_unchanged,'import_sets_equal':set(actual)=={m['module'] for m in modules},'actual_imported_modules':len(actual),'sidecar_present_count':sum(e['exists'] for e in sidecars),'sidecar_absent_count':sum(not e['exists'] for e in sidecars)}
write(A/'result.json',r);print(json.dumps(r));print((A/'output.log').read_text());sys.exit(0 if r['status']=='passed' else 1)
