from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
B=D/sys.argv[1];B.mkdir()
S=D/'sample';source=S/'NativeJointCompositionalActualSample.lean'
lp=str(S)+':'+str(J/'compositional-checker')+':'+(D/'LEAN_PATH').read_text().strip()
files={str(source):sha(source),str(Path(__file__)):sha(Path(__file__))}
for home in map(Path,lp.split(':')):
    for p in home.glob('*.olean'):
        for q in [p,p.with_suffix('.lean'),Path(str(p)+'.private'),Path(str(p)+'.server')]:
            if q.is_file():files[str(q)]=sha(q)
lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean');files[str(lean)]=sha(lean)
(B/'source.lean').write_bytes(source.read_bytes());(B/'runner.py').write_bytes(Path(__file__).read_bytes());(B/'LEAN_PATH').write_text(lp+'\n')
artifact=B/'NativeJointCompositionalActualSample.olean'
cmd=[str(lean),'-DwarningAsError=true','-R',str(S),'-o',str(artifact),str(source)]
(B/'inputs.json').write_text(json.dumps({'files':files,'command':cmd,'LEAN_PATH':lp,'scope':'Strict kernel check of the small actual emitted subtree and independent literal path equality.'},indent=2)+'\n')
start=time.monotonic()
with (B/'output.log').open('x') as f:p=subprocess.run(cmd,cwd=S,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
same=all(sha(Path(p))==h for p,h in files.items())
r={'status':'passed' if p.returncode==0 and same else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(B/'inputs.json'),'source_sha256':sha(source),'bound_inputs_unchanged':same}
if p.returncode==0:r['artifact_sha256']=sha(artifact)
(B/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True);print((B/'output.log').read_text()[-15000:],flush=True)
sys.exit(0 if r['status']=='passed' else 1)
