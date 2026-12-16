"""Audit unchanged compiled semantic module; never rebuild or change its proof inputs."""
from pathlib import Path
import hashlib,json,os,subprocess,time,sys
A=Path(__file__).resolve().parent;BASE=A.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
write=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
assert not (A/'inputs.json').exists()
prep=read(BASE/'preparation.json');assert prep['status']=='passed'
files=prep['files'].copy()
for p in [BASE/'preparation.json',BASE/'resolved-probe-imports.json',BASE/'probe-result.json',A/'run.py',A/'Audit.lean']:
 files[str(p)]=sha(p)
# Bind all existing module sidecars before importing the collector.
sidecars=[]
for row in read(BASE/'resolved-probe-imports.json'):
 art=Path(row['artifact'])
 for ext in ['.olean.private','.olean.server','.ilean','.ir']:
  p=art.with_suffix(ext);exists=p.is_file()
  item={'module':row['module'],'path':str(p),'exists':exists}
  if exists:item['sha256']=sha(p);files[str(p)]=item['sha256']
  sidecars.append(item)
write(A/'import-sidecars.json',sidecars)
files[str(A/'import-sidecars.json')]=sha(A/'import-sidecars.json')
assert all(sha(Path(p))==h for p,h in files.items())
lp=(BASE/'LEAN_PATH').read_text().strip()
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-s','262144',str(A/'Audit.lean')]
write(A/'inputs.json',{'files':files,'command':cmd,'LEAN_PATH':lp,'scope':'All declarations owned by compiled NativeJointSpecificationMeaning; complete type/body graph with builtin/memo axiom equality. All existing actual import .olean.private/.server/.ilean/.ir sidecars additionally bound, including absence checks.'})
t=time.monotonic()
with (A/'output.log').open('x') as f:p=subprocess.run(cmd,cwd=A,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(k))==h for k,h in files.items());actual=read(A/'imported-modules.json') if (A/'imported-modules.json').exists() else []
resolved=[];missing=[]
for n in actual:
 rel=Path(n.replace('.','/')+'.olean');q=next((Path(h)/rel for h in lp.split(':') if (Path(h)/rel).is_file()),None)
 if q is None or str(q) not in files:missing.append({'module':n,'artifact':str(q)})
 else:resolved.append({'module':n,'artifact':str(q),'sha256':files[str(q)]})
probe=read(BASE/'probe-imported-modules.json');same=set(actual)==set(probe)
sidecars_unchanged=all(Path(r['path']).is_file()==r['exists'] and (not r['exists'] or sha(Path(r['path']))==r['sha256']) for r in sidecars)
write(A/'resolved-import-artifacts.json',{'rows':resolved,'missing':missing})
r={'status':'passed' if p.returncode==0 and unchanged and not missing and same and sidecars_unchanged else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-t,'inputs_sha256':sha(A/'inputs.json'),'command':cmd,'bound_sources_artifacts_unchanged':unchanged,'all_actual_import_artifacts_bound':not missing,'probe_and_actual_import_sets_equal':same,'actual_imported_modules':len(actual),'import_sidecar_present_count':sum(r['exists'] for r in sidecars),'import_sidecar_absent_count':sum(not r['exists'] for r in sidecars),'all_import_sidecars_presence_and_hashes_unchanged':sidecars_unchanged}
write(A/'result.json',r);print(json.dumps(r),flush=True);print((A/'output.log').read_text()[-6000:],flush=True);sys.exit(0 if r['status']=='passed' else 1)
