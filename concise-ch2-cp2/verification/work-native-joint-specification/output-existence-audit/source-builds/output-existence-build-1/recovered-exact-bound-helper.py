from pathlib import Path
import hashlib,json,os,subprocess,sys,time,re
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];S=R/'verification/native-finite-expansion-canonical-checkpoint/candidate';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:];assert re.fullmatch('NativeJoint[A-Za-z]+',module);B=D/attempt;B.mkdir();source=D/(module+'.lean');artifact=source.with_suffix('.olean')
folders=[D,J/'finite',J/'rules',J/'normalization',J/'algebra',J/'extensions',J/'logic',J/'elaboration',J,S];lp=':'.join(map(str,folders))
files=[Path(__file__),source]
for home,stems in [(J,['NativeJointSyntax','NativeJointSentence']),(J/'algebra',['NativeJointScalarReflectionCore']),(J/'finite',['NativeJointFiniteRules','NativeJointFiniteInference']),(D,['NativeJointAdjointCertificate','NativeJointFiniteAdjointCertificate','NativeJointCertificateBuilders']),(J/'rules',['NativeJointCombinedCore']),(J/'normalization',['NativeJointReduction','NativeJointNormalization','NativeJointNormalizationInference','NativeJointRuleUnion']),(J/'extensions',['NativeJointExtensible','NativeJointExtensibleChecker','NativeJointComputationInference']),(J/'logic',['NativeJointSubstitution','NativeJointDerivation','NativeJointDecidable','NativeJointComputationRules']),(J/'elaboration',['NativeJointElaboration','NativeJointTypedMeaning']),(S/'Concise',['NativeGeometryCore','NativeIdealCore','NativeEqualityCore'])]:
 for stem in stems:
  for ext in ['.lean','.olean']:files.append(home/(stem+ext))
for p in D.glob('*.olean'):
 if p!=artifact:files.append(p)
pins={str(p):sha(p) for p in files};(B/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');(B/'source.lean').write_bytes(source.read_bytes());(B/'LEAN_PATH').write_text(lp+'\n');cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)];start=time.monotonic()
with (B/'compile.log').open('x') as f:r=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items());out={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':unchanged,'source_sha256':sha(source)}
if r.returncode==0:out['artifact_sha256']=sha(artifact)
(B/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((B/'compile.log').read_text()[-18000:],flush=True);sys.exit(0 if r.returncode==0 and unchanged else 1)
