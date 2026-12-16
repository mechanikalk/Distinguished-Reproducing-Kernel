from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];T=R/'verification/work-native-expansion-integration';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:];assert re.fullmatch(r'NativeJoint[A-Za-z]+',module) and re.fullmatch(r'[a-z0-9-]+',attempt)
B=D/attempt;B.mkdir();source=D/(module+'.lean');files=[Path(__file__),source,T/'LEAN_PATH']
for home,names in [(J/'elaboration',['NativeJointElaboration','NativeJointElaborationCorrect','NativeJointTypedMeaning','NativeJointCheckedMeaning']),(J/'logic',['NativeJointSubstitution','NativeJointDerivation','NativeJointDecidable','NativeJointProofChecker']),(J/'extensions',['NativeJointExtensible','NativeJointExtensibleChecker'])]:
 for name in names:
  for ext in ['.lean','.olean']:files.append(home/(name+ext))
for p in D.glob('*.olean'):files.append(p)
for n in ['NativeJointSyntax']:
 for ext in ['.lean','.olean']:files.append(J/(n+ext))
base=(T/'LEAN_PATH').read_text().strip();lp=':'.join(map(str,[D,J/'extensions',J/'logic',J/'elaboration',J]))+':'+base
for p in (Path(base.split(':')[0])/'Concise').glob('*.olean'):files.append(p)
pins={str(p):sha(p) for p in files if p!=source.with_suffix('.olean')};(B/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');(B/'source.lean').write_bytes(source.read_bytes());(B/'build.py').write_bytes(Path(__file__).read_bytes());(B/'LEAN_PATH').write_text(lp+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(source.with_suffix('.olean')),str(source)];start=time.monotonic()
with (B/'compile.log').open('x') as log:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
r={'exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':all(sha(Path(p))==h for p,h in pins.items()),'source_sha256':sha(source)}
if p.returncode==0:r['artifact_sha256']=sha(source.with_suffix('.olean'))
(B/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True);print((B/'compile.log').read_text()[-10000:],flush=True);sys.exit(0 if p.returncode==0 and r['bound_inputs_unchanged'] else 1)
