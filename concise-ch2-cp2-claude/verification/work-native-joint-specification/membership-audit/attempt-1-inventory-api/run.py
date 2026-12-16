from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;J=D.parent;M=J/'membership';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'inputs.json').exists();cohort=read(M/'arbitrary-source-cohort.json');B=M/'arbitrary-target-build-2';base=read(B/'inputs.json');files={}
for p,h in base['files'].items():assert sha(Path(p))==h,p;files[p]=h
for n,row in cohort['modules'].items():
 for ext,key in [('.lean','source_sha256'),('.olean','artifact_sha256')]:
  p=M/(n+ext);assert sha(p)==row[key];files[str(p)]=sha(p)
 br=read(M/row['build']/'result.json');assert br['exit_code']==0 and br['bound_inputs_unchanged']
 for p in (M/row['build']).iterdir():
  if p.is_file():files[str(p)]=sha(p)
for p in [D/'run.py',D/'Audit.lean',D/'prepare.py',D/'collector-provenance.json',M/'arbitrary-source-cohort.json',J/'joint-proof/soundness-build-1/inputs.json',J/'joint-proof/soundness-build-1/result.json']:files[str(p)]=sha(p)
lp=(B/'LEAN_PATH').read_text().strip();cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')]
inputs={'files':files,'command':cmd,'LEAN_PATH':lp,'source_cohort_sha256':sha(M/'arbitrary-source-cohort.json'),'scope':'Fresh actual-owned three-module native-section interpretation and arbitrary-code joint membership audit. Complete TYPE/BODY and inductive graph, all owned builtin/memo axiom equality. Actual imported artifacts are bound before/after; no main writes.'};(D/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n');start=time.monotonic()
with (D/'output.log').open('x') as f:p=subprocess.run(cmd,cwd=M,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(k))==h for k,h in files.items());actual=read(D/'imported-modules.json') if (D/'imported-modules.json').exists() else [];resolved=[];missing=[]
for n in actual:
 rel=Path(n.replace('.','/')+'.olean');q=next((Path(h)/rel for h in lp.split(':') if (Path(h)/rel).is_file()),None)
 if q is None or str(q) not in files:missing.append({'module':n,'artifact':str(q)})
 else:resolved.append({'module':n,'artifact':str(q),'sha256':files[str(q)]})
(D/'resolved-import-artifacts.json').write_text(json.dumps({'rows':resolved,'missing':missing},indent=2)+'\n');r={'status':'passed' if p.returncode==0 and unchanged and not missing else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(D/'inputs.json'),'command':cmd,'bound_sources_artifacts_unchanged':unchanged,'all_actual_import_artifacts_bound':not missing,'actual_imported_modules':len(actual)};(D/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True);print((D/'output.log').read_text()[-10000:],flush=True);sys.exit(0 if r['status']=='passed' else 1)
