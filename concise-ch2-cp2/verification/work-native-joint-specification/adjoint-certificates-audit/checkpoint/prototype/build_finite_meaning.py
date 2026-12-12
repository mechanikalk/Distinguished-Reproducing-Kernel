from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];T=R/'verification/work-native-expansion-integration';S=R/'verification/native-finite-expansion-canonical-checkpoint';A=J/'algebra';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
B=D/sys.argv[1];B.mkdir();source=D/'NativeJointFiniteAdjointCertificateMeaning.lean';artifact=source.with_suffix('.olean')
result_path=A/'semantics-build-8/result.json';sem=read(result_path);assert sem['exit_code']==0 and sem['source_sha256']==sha(A/'NativeJointScalarReflectionSemantics.lean') and sem['artifact_sha256']==sha(A/'NativeJointScalarReflectionSemantics.olean');assert sem['bound_inputs_unchanged'] and '-DwarningAsError=true' in sem['command'];assert sem['inputs_sha256']==sha(result_path.parent/'inputs.json')
files={str(Path(__file__)):sha(Path(__file__)),str(source):sha(source),str(result_path):sha(result_path),str(result_path.parent/'inputs.json'):sha(result_path.parent/'inputs.json')}
for p,h in read(result_path.parent/'inputs.json').items():assert sha(Path(p))==h,p;files[p]=h
for p in [D/'NativeJointAdjointCertificate.lean',D/'NativeJointAdjointCertificate.olean',A/'NativeJointScalarReflectionSemantics.lean',A/'NativeJointScalarReflectionSemantics.olean']:files[str(p)]=sha(p)
for home,stems in [(J/'finite',['NativeJointFiniteRules','NativeJointFiniteInference']),(D,['NativeJointFiniteAdjointCertificate','NativeJointCertificateBuilders','NativeJointAdjointCertificateMeaning']),(J/'rules',['NativeJointCombinedCore']),(J/'normalization',['NativeJointReduction','NativeJointNormalization','NativeJointNormalizationInference','NativeJointRuleUnion']),(J/'logic',['NativeJointComputationRules']),(J/'extensions',['NativeJointComputationInference'])]:
 for stem in stems:
  for ext in ['.lean','.olean']:
   p=home/(stem+ext);files[str(p)]=sha(p)
for rel,h in read(S/'inputs.json')['files'].items():
 p=R/rel
 if '.olean' in p.name and p.suffix in {'.olean','.private','.server'}:assert sha(p)==h,p;files[str(p)]=h
for p in (S/'candidate/Concise').glob('*.olean'):files[str(p)]=sha(p)
base=(result_path.parent/'LEAN_PATH').read_text().strip();base=base.replace(str(T/'candidate'),str(S/'candidate'));lp=':'.join(map(str,[D,J/'finite',J/'rules',J/'normalization']))+':'+base
(B/'inputs.json').write_text(json.dumps(files,indent=2)+'\n');(B/'source.lean').write_bytes(source.read_bytes());(B/'build.py').write_bytes(Path(__file__).read_bytes());(B/'LEAN_PATH').write_text(lp+'\n');cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)];start=time.monotonic()
with (B/'compile.log').open('x') as f:r=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in files.items());out={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':unchanged,'source_sha256':sha(source),'reflection_semantic_result_sha256':sha(result_path)}
if r.returncode==0:out['artifact_sha256']=sha(artifact)
(B/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((B/'compile.log').read_text()[-14000:]);sys.exit(0 if r.returncode==0 and unchanged else 1)
