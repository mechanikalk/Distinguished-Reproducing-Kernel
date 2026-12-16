from pathlib import Path
import hashlib,json,os,subprocess,sys,time,shutil
D=Path(__file__).resolve().parent;J=D.parent;name,attempt=sys.argv[1:];B=D/attempt;assert not B.exists();B.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();src=D/(name+'.lean');lp=str(D)+':'+(J/'certificates/finite-adjoint-concrete-build-1/LEAN_PATH').read_text().strip();files={}
for home,mods in [(J,['NativeJointSyntax']),(J/'elaboration',['NativeJointElaboration','NativeJointTypedMeaning']),(J/'logic',['NativeJointSubstitution','NativeJointDerivation','NativeJointDecidable']),(J/'extensions',['NativeJointExtensible','NativeJointExtensibleChecker'])]:
 for m in mods:
  for e in ['.lean','.olean']:p=home/(m+e);files[str(p)]=sha(p)
for p in D.glob('*.lean'):files[str(p)]=sha(p)
for p in D.glob('*.olean'):files[str(p)]=sha(p)
files[str(D/'build.py')]=sha(D/'build.py');shutil.copy2(src,B/'source.lean');shutil.copy2(D/'build.py',B/'build.py');(B/'LEAN_PATH').write_text(lp+'\n');cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-o',str(D/(name+'.olean')),str(src)];(B/'inputs.json').write_text(json.dumps({'files':files,'command':cmd,'LEAN_PATH':lp},indent=2)+'\n');start=time.monotonic()
with (B/'compile.log').open('w') as f:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
output=str(D/(name+'.olean'));changed=[k for k,h in files.items() if k!=output and sha(Path(k))!=h];r={'status':'passed' if p.returncode==0 and not changed else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':not changed,'changed_inputs':changed,'source_sha256':sha(src),'artifact_sha256':sha(Path(output)) if p.returncode==0 else None};(B/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));print((B/'compile.log').read_text());sys.exit(0 if r['status']=='passed' else 1)
