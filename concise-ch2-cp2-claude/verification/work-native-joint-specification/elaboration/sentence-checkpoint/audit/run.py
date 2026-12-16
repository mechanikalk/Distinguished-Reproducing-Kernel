from pathlib import Path
import os,subprocess,json,hashlib,time,sys
D=Path(__file__).resolve().parent;E=D.parent;J=E.parent;R=J.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'result.json').exists()
inputs={};co=read(E/'sentence-source-cohort.json');source_builds={}
for row in co['modules']:
 for k,h in [('source','source_sha256'),('artifact','artifact_sha256')]:
  p=Path(row[k]);assert sha(p)==row[h];inputs[str(p)]=row[h]
 b=Path(row['build_result']);res=read(b);assert res['exit_code']==0 and res['bound_inputs_unchanged'];assert '-DwarningAsError=true' in res['command']
 assert res['inputs_sha256']==sha(b.parent/'inputs.json');inputs[str(b)]=sha(b);inputs[str(b.parent/'inputs.json')]=sha(b.parent/'inputs.json');source_builds[row['module']]={'result_sha256':sha(b),'inputs_sha256':res['inputs_sha256']}
# Same unchanged external library artifacts bound by the completed source-model audit.
for p,h in read(J/'semantic-audit-v2/inputs.json')['files'].items():
 p=Path(p)
 if '.olean' in p.name and not p.is_relative_to(R/'verification'):
  assert sha(p)==h,str(p);inputs[str(p)]=h
# The selected complete frozen155 package physically supplies the Concise prefix.
F=R/'verification/native-kernel-return-canonical-checkpoint/candidate'
for p in F.rglob('*'):
 if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name):inputs[str(p)]=sha(p)
for stem in ['NativeJointElaboration','NativeJointElaborationCorrect','NativeJointTypedMeaning','NativeJointCheckedMeaning']:
 for ext in ['.lean','.olean']:
  p=E/(stem+ext);inputs[str(p)]=sha(p)
for stem in ['NativeJointSyntax','NativeJointSentence','rows/NativeSectionRows','model/NativeJointSourceModel','model/NativeJointRelationModel']:
 for ext in ['.lean','.olean']:
  p=J/(stem+ext);inputs[str(p)]=sha(p)
for p in (R/'Concise').glob('*.lean'):inputs[str(p)]=sha(p)
for p in [R/'Concise.lean',E/'sentence-source-cohort.json',E/'generic-source-cohort.json',D/'Audit.lean',Path(__file__)]:inputs[str(p)]=sha(p)
lp=(E/'NativeJointSentenceSpecification-build-2/LEAN_PATH').read_text().strip();(D/'LEAN_PATH').write_text(lp+'\n');inputs[str(D/'LEAN_PATH')]=sha(D/'LEAN_PATH')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')]
binding={'command':cmd,'LEAN_PATH':lp,'files':inputs,'strict_source_builds':source_builds,'scope':'Six actual owned modules; fresh builtin/memo AX and full imported TYPE/BODY graph. Compact staged syntax and generic ScalarOps interpretation exact modules require AX[]. Source-equivalence semantics retain explicit complex/function/Lean foundations. No joint proof acceptance/membership claim.'};(D/'inputs.json').write_text(json.dumps(binding,indent=2)+'\n');start=time.time()
with (D/'output.log').open('w') as f:r=subprocess.run(cmd,cwd=E,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in inputs.items());resolved=[];missing=[]
if (D/'imported-modules.json').exists():
 for m in read(D/'imported-modules.json'):
  rel=Path(m.replace('.','/')+'.olean');hit=next((Path(part)/rel for part in lp.split(':') if (Path(part)/rel).is_file()),None)
  if hit is None or str(hit) not in inputs:missing.append({'module':m,'resolved':str(hit)})
  else:resolved.append({'module':m,'artifact':str(hit),'sha256':inputs[str(hit)]})
(D/'resolved-import-artifacts.json').write_text(json.dumps({'rows':resolved,'missing':missing},indent=2)+'\n');out={'status':'passed' if r.returncode==0 and unchanged and not missing else 'failed','exit_code':r.returncode,'seconds':time.time()-start,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged,'all_imported_primary_artifacts_bound':not missing,'actual_imported_modules':len(resolved),'command':cmd};(D/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((D/'output.log').read_text()[-6000:]);sys.exit(0 if out['status']=='passed' else 1)
