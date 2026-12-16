from pathlib import Path
import hashlib,json,shutil,re
J=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification');D=J/'generic-audit';D.mkdir();F=D/'imports';F.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
branches={
'NativeJointElaboration':('elaboration','NativeJointElaboration-build-4'),
'NativeJointElaborationCorrect':('elaboration','NativeJointElaborationCorrect-build-11'),
'NativeJointTypedMeaning':('elaboration','NativeJointTypedMeaning-build-2'),
'NativeJointCheckedMeaning':('elaboration','NativeJointCheckedMeaning-build-1'),
'NativeJointSubstitution':('logic','substitution-build-4'),
'NativeJointDerivation':('logic','derivation-build-1'),
'NativeJointDecidable':('logic','decidable-build-1'),
'NativeJointProofChecker':('logic','checker-build-5'),
'NativeJointProofChecks':('logic','proofchecks-build-1'),
'NativeJointProofCodecs':('logic','proofcodecs-build-3'),
'NativeJointBooleanCountermodel':('countermodels','build-1')}
origins={};builds={};historical_input_drift=[]
for n,(home,b) in branches.items():
 B=J/home/b;r=read(B/'result.json');assert r['exit_code']==0 and r['bound_inputs_unchanged'] and '-DwarningAsError=true' in r['command'];assert r['inputs_sha256']==sha(B/'inputs.json')
 ip=read(B/'inputs.json');ip=ip.get('files',ip)
 # Old build inputs can include builder scripts later extended for unrelated builds;
 # keep the exact original input record and classify drift rather than hiding it.
 for p,h in ip.items():
  if sha(Path(p))!=h:historical_input_drift.append({'build':str(B),'path':p,'historical_sha256':h,'current_sha256':sha(Path(p))})
 for ext in ['.lean','.olean']:
  p=J/home/(n+ext);q=F/(n+ext);shutil.copy2(p,q);origins[str(q.relative_to(D))]={'path':str(p),'sha256':sha(p)}
 assert sha(F/(n+'.olean'))==r['artifact_sha256']
 assert sha(F/(n+'.lean'))==ip[str(J/home/(n+'.lean'))]
 out=D/'source-builds'/n;out.mkdir(parents=True)
 for p in B.iterdir():
  if p.is_file():shutil.copy2(p,out/p.name)
 builds[n]={'original_build':str(B),'inputs_sha256':sha(B/'inputs.json'),'result_sha256':sha(B/'result.json'),'source_sha256':sha(F/(n+'.lean')),'artifact_sha256':sha(F/(n+'.olean'))}
for n in ['NativeJointSyntax','NativeJointSentence','NativeJointCodecs']:
 for ext in ['.lean','.olean']:
  p=J/(n+ext);q=F/(n+ext);shutil.copy2(p,q);origins[str(q.relative_to(D))]={'path':str(p),'sha256':sha(p)}
cd=J/'codec-dependencies';m=read(cd/'manifest.json')
for n,r in m['modules'].items():
 for ext,k in [('.lean','source_sha256'),('.olean','olean_sha256')]:
  p=cd/(n.replace('.','/')+ext);assert sha(p)==r[k];q=F/(n.replace('.','/')+ext);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);origins[str(q.relative_to(D))]={'path':str(p),'sha256':sha(p)}
assert not historical_input_drift,historical_input_drift
imports={str(p.relative_to(F)):[x for x in re.findall(r'^import (.+)$',p.read_text(),re.M)] for p in F.rglob('*.lean')}
assert not any('Mathlib' in i or 'Drk' in i for a in imports.values() for i in a)
(D/'preparation.json').write_text(json.dumps({'scope':'Fixed11 new generic owners; imported raw3 and5 codec dependencies are separately bound prerequisites. Restricted import forest, no Mathlib/Drk path.','modules':list(branches),'source_builds':builds,'source_origins':origins,'historical_input_drift':historical_input_drift,'source_imports':imports,'generic_cohort_sha256':sha(J/'elaboration/generic-source-cohort.json')},indent=2)+'\n')
s=(J/'semantic-audit-v2/Audit.lean').read_text();s=s.replace('import NativeJointExternalAssembly','\n'.join('import '+n for n in branches));s=s.replace('NativeJointSemanticAudit','NativeJointGenericAudit');s=s.replace(str(J/'semantic-audit-v2'),str(D));s=s.replace('#[`NativeSectionRows, `NativeJointSourceModel, `NativeJointRelationModel, `NativeJointExternalAssembly]','#[ '+', '.join('`'+n for n in branches)+' ]')
a=s.index('  let historicalModules :');b=s.index('  let mut expressions :',a);s=s[:a]+s[b:]
s=s.replace('ordinary joint semantic owners','generic logical layer owners')
(D/'Audit.lean').write_text(s)
print(json.dumps({'directory':str(D),'modules':len(branches),'forest_modules':len(imports),'historical_drift':historical_input_drift}))
