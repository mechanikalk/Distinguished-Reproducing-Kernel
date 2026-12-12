from pathlib import Path
import os,subprocess,json,hashlib,time
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
inputs={};source_builds={}
for branch in ['rows/rows-build-3','model/model-build-2','model/relation-build-4','proof/assembly-build-1']:
 b=J/branch;result=read(b/'result.json');assert result['exit_code']==0 and result['bound_sources_artifacts_unchanged'] and '-DwarningAsError=true' in result['command'];assert sha(b/'inputs.json')==result['inputs_sha256']
 for rel,h in read(b/'inputs.json').items():
  p=R/rel;assert sha(p)==h,rel;inputs[str(p)]=h
 source_builds[branch]={'inputs_sha256':sha(b/'inputs.json'),'result_sha256':sha(b/'result.json'),'source_sha256':result['source_sha256'],'artifact_sha256':result['artifact_sha256']}
for rel,h in read(R/'verification/native-finite-expansion-canonical-checkpoint/inputs.json')['files'].items():
 p=R/rel
 # Bind the previously identified imported library artifacts, rather than mutable
 # integration evidence or unrelated current main files.
 if '.olean' in p.name and p.suffix in {'.olean','.private','.server'}:
  assert sha(p)==h,str(p);inputs[str(p)]=h
for stem in ['rows/NativeSectionRows','model/NativeJointSourceModel','model/NativeJointRelationModel','proof/NativeJointExternalAssembly']:
 for ext in ['.lean','.olean']:p=J/(stem+ext);inputs[str(p)]=sha(p)
lp=(J/'proof/assembly-build-1/LEAN_PATH').read_text().strip();inputs[str(D/'Audit.lean')]=sha(D/'Audit.lean');inputs[str(D/'run.py')]=sha(D/'run.py');inputs[str(J/'proof/assembly-build-1/LEAN_PATH')]=sha(J/'proof/assembly-build-1/LEAN_PATH')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')];binding={'command':cmd,'LEAN_PATH':lp,'files':inputs,'strict_source_builds':source_builds,'scope':'Exactly four ordinary semantic modules; fresh owned builtin/memo AX, raw type/body/universe expressions and full imported dependency graph. No native joint proof-checker acceptance claim.'};(D/'inputs.json').write_text(json.dumps(binding,indent=2)+'\n');start=time.time()
with (D/'output.log').open('w') as f:r=subprocess.run(cmd,cwd=J,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in inputs.items());resolved=[];missing=[]
if (D/'imported-modules.json').exists():
 for m in read(D/'imported-modules.json'):
  rel=Path(m.replace('.','/')+'.olean');paths=[Path(part)/rel for part in lp.split(':')];hit=next((p for p in paths if p.is_file()),None)
  if hit is None or str(hit) not in inputs:missing.append({'module':m,'resolved':str(hit)})
  else:resolved.append({'module':m,'artifact':str(hit),'sha256':inputs[str(hit)]})
(D/'resolved-import-artifacts.json').write_text(json.dumps({'rows':resolved,'missing':missing},indent=2)+'\n');out={'status':'passed' if r.returncode==0 and unchanged and not missing else 'failed','exit_code':r.returncode,'seconds':time.time()-start,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged,'all_imported_primary_artifacts_bound':not missing,'actual_imported_modules':len(resolved),'command':cmd};(D/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((D/'output.log').read_text())
