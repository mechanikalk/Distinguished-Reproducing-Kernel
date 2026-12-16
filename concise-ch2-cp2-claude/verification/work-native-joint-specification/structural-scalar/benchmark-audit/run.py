from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;B=D.parent;J=B.parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());files={}
assert not (D/'inputs.json').exists()
for n,row in read(D/'private-import-bindings.json').items():
 for v in row.values():
  for key in ['origin','copy']:p=Path(v[key]);assert sha(p)==v['sha256'];files[str(p)]=sha(p)
for k,h in read(J/'algebra/audit/inputs.json')['files'].items():
 p=Path(k)
 if '/.elan/manual-toolchains/lean-4.29.1-direct/' in k and p.suffix in {'.olean','.private','.server'}:assert sha(p)==h;files[k]=h
for p in [D/'Audit.lean',D/'run.py',D/'private-import-bindings.json',B/'benchmark-source-cohort.json']:files[str(p)]=sha(p)
for row in read(B/'benchmark-source-cohort.json')['modules'].values():
 for p in (B/row['build']).iterdir():
  if p.is_file():files[str(p)]=sha(p)
lp=str(D/'imports')+':/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/lib/lean';cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')];(D/'inputs.json').write_text(json.dumps({'files':files,'command':cmd,'LEAN_PATH':lp,'scope':'Exact six structural scalar and fixed finite benchmark module owners; physically restricted private forest plus pinned Lean standard library only.'},indent=2)+'\n');start=time.monotonic()
with (D/'output.log').open('x') as log:p=subprocess.run(cmd,cwd=B,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
actual=read(D/'imported-modules.json') if (D/'imported-modules.json').exists() else [];resolved=[];missing=[]
for m in actual:
 rel=Path(m.replace('.','/')+'.olean');hit=next((Path(base)/rel for base in lp.split(':') if (Path(base)/rel).is_file()),None)
 if hit is None or str(hit) not in files:missing.append({'module':m,'artifact':str(hit)})
 else:resolved.append({'module':m,'artifact':str(hit),'sha256':files[str(hit)]})
(D/'resolved-import-artifacts.json').write_text(json.dumps({'rows':resolved,'missing':missing},indent=2)+'\n');unchanged=all(sha(Path(k))==h for k,h in files.items());banned=[m for m in actual if m.startswith(('Mathlib','Drk'))];r={'status':'passed' if p.returncode==0 and unchanged and not missing and not banned else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(D/'inputs.json'),'command':cmd,'bound_sources_artifacts_unchanged':unchanged,'all_actual_import_artifacts_bound':not missing,'imported_modules':len(actual),'forbidden_module_imports':banned};(D/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));print((D/'output.log').read_text()[-8000:]);sys.exit(0 if r['status']=='passed' else 1)
