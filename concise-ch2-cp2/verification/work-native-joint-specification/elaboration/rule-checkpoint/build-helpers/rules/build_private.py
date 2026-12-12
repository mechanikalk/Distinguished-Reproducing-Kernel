"""Strict combined-rule/model builds with the exact fixed component cohorts."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
DROOT=Path(__file__).resolve().parent;J=DROOT.parent
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Y=R/'verification/work-native-kernel-return';C=Y/'canonical-candidate'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*',module)
assert re.fullmatch(r'[A-Za-z0-9-]+',attempt)
D=DROOT/attempt;D.mkdir();source=DROOT/(module+'.lean')
paths=[Path(__file__),source]
for directory,names in [
 (J,['NativeJointSyntax','NativeJointSentence']),
 (J/'logic',['NativeJointSubstitution','NativeJointDerivation','NativeJointDecidable','NativeJointComputationRules']),
 (J/'elaboration',['NativeJointElaboration','NativeJointElaborationCorrect','NativeJointTypedMeaning',
  'NativeJointCheckedMeaning','NativeJointSentenceMeaning','NativeJointSentenceEquivalence',
  'NativeJointSentenceStaged','NativeJointGenericSentence','NativeJointSentenceReduction','NativeJointSentenceSpecification']),
 (J/'extensions',['NativeJointExtensible','NativeJointExtensibleChecker','NativeJointComputationInference']),
 (J/'normalization',['NativeJointReduction','NativeJointNormalization','NativeJointNormalizationInference','NativeJointRuleUnion']),
 (J/'algebra',['NativeJointScalarReflectionCore','NativeJointScalarReflectionSemantics']),
 (J/'rows',['NativeSectionRows']),
 (J/'model',['NativeJointSourceModel','NativeJointRelationModel'])]:
 for name in names:
  for suffix in ['.lean','.olean']:paths.append(directory/(name+suffix))
cohort=json.loads((Y/'canonical-source-cohort.json').read_text());paths.append(Y/'canonical-source-cohort.json')
for name,h in cohort['sources'].items():
 assert sha(C/name)==h
 paths.extend([C/name,(C/name).with_suffix('.olean')])
assert sha(J/'algebra/NativeJointScalarReflectionCore.lean')=='b3f0c23760c6da2b972716f418ada4987d83c392fe20376cec25f588ba9ae77e'
assert sha(J/'algebra/NativeJointScalarReflectionSemantics.lean')=='17c20dc3420ff1ca5e6bc201a166ddcd1c0577e5773b322869c6f22044f695cb'
paths.extend(p for p in DROOT.glob('*') if p.is_file() and p.suffix in ['.lean','.olean'] and p!=source.with_suffix('.olean'))
pins={str(p):sha(p) for p in paths}
(D/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
(D/'source.lean').write_bytes(source.read_bytes());(D/'helper.py').write_bytes(Path(__file__).read_bytes())
leanpath=':'.join(map(str,[DROOT,J/'algebra',J/'normalization',J/'extensions',J/'elaboration',J/'logic',J]))+':'+(J/'model/LEAN_PATH').read_text().strip()
(D/'LEAN_PATH').write_text(leanpath+'\n')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(DROOT),'-o',str(source.with_suffix('.olean')),str(source)]
started=time.monotonic()
with (D/'compile.log').open('w') as log:
 p=subprocess.run(command,cwd=DROOT,env=dict(os.environ,LEAN_PATH=leanpath),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items())
result={'exit_code':p.returncode,'seconds':time.monotonic()-started,'command':command,'bound_inputs_unchanged':unchanged,'source_sha256':sha(source),'inputs_sha256':sha(D/'inputs.json')}
if p.returncode==0:result['artifact_sha256']=sha(source.with_suffix('.olean'))
(D/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True);print((D/'compile.log').read_text()[-8000:],flush=True)
sys.exit(0 if p.returncode==0 and unchanged else 1)
