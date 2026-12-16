from pathlib import Path
import os,subprocess,json,hashlib,time,sys
D=Path(__file__).resolve().parent;E=D.parent;J=E.parent;R=J.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());inputs={};builds={};assert not (D/'result.json').exists()
mods=[('normalization','NativeJointReduction','reduction-build-1'),('normalization','NativeJointNormalization','normalization-build-1'),('normalization','NativeJointNormalizationInference','inference-build-1'),('normalization','NativeJointRuleUnion','union-build-1'),('normalization','NativeJointNormalizationChecks','checks-build-2'),('rules','NativeJointCombinedCore','combined-build-1'),('rules','NativeJointComplexRules','model-build-1')]
for branch,n,b in mods:
 B=J/branch/b;r=read(B/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged'];assert '-DwarningAsError=true' in r['command'];assert sha(B/'inputs.json')==r['inputs_sha256']
 for ext,key in [('.lean','source_sha256'),('.olean','artifact_sha256')]:p=J/branch/(n+ext);assert sha(p)==r[key];inputs[str(p)]=sha(p)
 for f in ['result.json','inputs.json']:inputs[str(B/f)]=sha(B/f)
 builds[n]={'result_sha256':sha(B/'result.json'),'inputs_sha256':sha(B/'inputs.json')}
for p,h in read(E/'sentence-audit/inputs.json')['files'].items():
 p=Path(p)
 if '.olean' in p.name and not p.is_relative_to(R/'verification'):
  assert sha(p)==h;inputs[str(p)]=h
lp=(J/'rules/model-build-1/LEAN_PATH').read_text().strip();(D/'LEAN_PATH').write_text(lp+'\n')
for part in lp.split(':'):
 base=Path(part)
 if not base.is_relative_to(R/'verification'):continue
 iterator=base.rglob('*') if base.name=='canonical-candidate' else base.glob('*')
 for p in iterator:
  if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name):inputs[str(p)]=sha(p)
for p in (R/'Concise').glob('*.lean'):inputs[str(p)]=sha(p)
for p in [R/'Concise.lean',D/'Audit.lean',Path(__file__),D/'LEAN_PATH']:inputs[str(p)]=sha(p)
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')];binding={'command':cmd,'LEAN_PATH':lp,'files':inputs,'strict_source_builds':builds,'scope':'Exactly normalization5 plus CombinedCore/ComplexRules2; fresh actual-owned builtin/memo AX/full imported graph, not a repeat query of six literal interpretation modules. CombinedCore AX[]; all other owned AX <= standard3. Pure module Mathlib/Drk closure checked separately.'};(D/'inputs.json').write_text(json.dumps(binding,indent=2)+'\n');start=time.time()
with (D/'output.log').open('w') as f:r=subprocess.run(cmd,cwd=J,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in inputs.items());resolved=[];missing=[]
if (D/'imported-modules.json').exists():
 for m in read(D/'imported-modules.json'):
  rel=Path(m.replace('.','/')+'.olean');hit=next((Path(q)/rel for q in lp.split(':') if (Path(q)/rel).is_file()),None)
  if hit is None or str(hit) not in inputs:missing.append({'module':m,'resolved':str(hit)})
  else:resolved.append({'module':m,'artifact':str(hit),'sha256':inputs[str(hit)]})
(D/'resolved-import-artifacts.json').write_text(json.dumps({'rows':resolved,'missing':missing},indent=2)+'\n');out={'status':'passed' if r.returncode==0 and unchanged and not missing else 'failed','exit_code':r.returncode,'seconds':time.time()-start,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged,'all_imported_primary_artifacts_bound':not missing,'actual_imported_modules':len(resolved),'command':cmd};(D/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((D/'output.log').read_text()[-6000:]);sys.exit(0 if out['status']=='passed' else 1)
