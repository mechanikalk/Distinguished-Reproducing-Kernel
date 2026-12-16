from pathlib import Path
import os,json,hashlib,subprocess,sys,time
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1]
label=sys.argv[1];source=D/'NativeUniquePairCodecs.lean';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert not (D/(label+'-result.json')).exists()
(D/(label+'.source.lean')).write_bytes(source.read_bytes())
inputs={str(p.relative_to(R)):sha(p) for p in [source,N/'LEAN_PATH',R/'Concise/NativeGeometryCodecs.lean',R/'Concise/NativeGeometryCore.lean']}
for area in ['unique','ideal']:
 for p in (N/area).glob('*'):
  if p.suffix in ['.lean','.olean']:inputs[str(p.relative_to(R))]=sha(p)
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(D/'NativeUniquePairCodecs.olean'),str(source)]
start=time.monotonic()
with (D/(label+'.log')).open('w') as log:r=subprocess.run(cmd,cwd=R,env=dict(os.environ,LEAN_PATH=(N/'LEAN_PATH').read_text().strip()),stdout=log,stderr=subprocess.STDOUT)
result={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs':inputs,'source_unchanged':sha(source)==inputs[str(source.relative_to(R))]}
if not r.returncode:result['artifact_sha256']=sha(D/'NativeUniquePairCodecs.olean')
(D/(label+'-result.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));print((D/(label+'.log')).read_text());sys.exit(r.returncode)
