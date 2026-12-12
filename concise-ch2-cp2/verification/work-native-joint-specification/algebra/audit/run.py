from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;A=D.parent;J=A.parent;R=J.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'inputs.json').exists();cohort=read(A/'source-cohort.json');files={}
for n,row in cohort['modules'].items():
 for ext,key in [('.lean','source_sha256'),('.olean','artifact_sha256')]:p=A/(n+ext);assert sha(p)==row[key];files[str(p)]=row[key]
 b=A/row['build']
 for name in ['inputs.json','result.json','source.lean','compile.log','build.py']:p=b/name;files[str(p)]=sha(p)
for rel,h in read(R/'verification/native-finite-expansion-canonical-checkpoint/inputs.json')['files'].items():
 p=R/rel
 if '.olean' in p.name and p.suffix in {'.olean','.private','.server'}:assert sha(p)==h;files[str(p)]=h
for home,names in [(J/'elaboration',['NativeJointElaboration','NativeJointTypedMeaning']),(J/'logic',['NativeJointSubstitution','NativeJointDerivation','NativeJointDecidable']),(J/'extensions',['NativeJointExtensible','NativeJointExtensibleChecker'])]:
 for n in names:
  for ext in ['.lean','.olean']:p=home/(n+ext);files[str(p)]=sha(p)
for ext in ['.lean','.olean']:p=J/('NativeJointSyntax'+ext);files[str(p)]=sha(p)
for p in [D/'run.py',D/'Audit.lean',A/'source-cohort.json',A/'semantics-build-8/LEAN_PATH']:files[str(p)]=sha(p)
lp=(A/'semantics-build-8/LEAN_PATH').read_text().strip();cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')]
inputs={'files':files,'command':cmd,'LEAN_PATH':lp,'scope':'Actual3 final scalar-reflection module owners, fresh builtin/memo AX and full imported TYPE/BODY graph. Historical build input records are preserved; only current actual import bindings are asserted unchanged now.'};(D/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n');start=time.monotonic()
with (D/'output.log').open('x') as log:p=subprocess.run(cmd,cwd=A,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in files.items());resolved=[];missing=[]
if (D/'imported-modules.json').exists():
 for m in read(D/'imported-modules.json'):
  rel=Path(m.replace('.','/')+'.olean');hit=next((Path(base)/rel for base in lp.split(':') if (Path(base)/rel).is_file()),None)
  if hit is None or str(hit) not in files:missing.append({'module':m,'artifact':str(hit)})
  else:resolved.append({'module':m,'artifact':str(hit),'sha256':files[str(hit)]})
(D/'resolved-import-artifacts.json').write_text(json.dumps({'rows':resolved,'missing':missing},indent=2)+'\n');r={'status':'passed' if p.returncode==0 and unchanged and not missing else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(D/'inputs.json'),'command':cmd,'bound_sources_artifacts_unchanged':unchanged,'all_actual_import_artifacts_bound':not missing,'imported_modules':len(resolved)};(D/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True);print((D/'output.log').read_text()[-10000:],flush=True);sys.exit(0 if r['status']=='passed' else 1)
