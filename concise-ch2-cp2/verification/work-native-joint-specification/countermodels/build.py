from pathlib import Path
import os,subprocess,hashlib,json,time,sys
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];E=J/'elaboration';L=J/'logic';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();attempt=D/sys.argv[1];attempt.mkdir()
src=D/'NativeJointBooleanCountermodel.lean';paths=[Path(__file__),src,J/'NativeJointSyntax.lean',J/'NativeJointSyntax.olean',J/'NativeJointSentence.lean',J/'NativeJointSentence.olean']
for home,names in [(E,['NativeJointElaboration','NativeJointTypedMeaning']),(L,['NativeJointSubstitution','NativeJointDerivation','NativeJointDecidable','NativeJointProofChecker'])]:
 for n in names:
  paths.extend([home/(n+'.lean'),home/(n+'.olean')])
pins={str(p):sha(p) for p in paths};(attempt/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');(attempt/'source.lean').write_bytes(src.read_bytes())
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(src.with_suffix('.olean')),str(src)];t=time.monotonic()
with (attempt/'compile.log').open('x') as out:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':':'.join(map(str,[D,L,E,J]))},stdout=out,stderr=subprocess.STDOUT)
r={'exit_code':p.returncode,'seconds':time.monotonic()-t,'command':cmd,'inputs_sha256':sha(attempt/'inputs.json'),'bound_inputs_unchanged':all(sha(Path(p))==h for p,h in pins.items()),'source_sha256':sha(src)}
if p.returncode==0:r['artifact_sha256']=sha(src.with_suffix('.olean'))
(attempt/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));print((attempt/'compile.log').read_text());sys.exit(0 if p.returncode==0 and r['bound_inputs_unchanged'] else 1)
