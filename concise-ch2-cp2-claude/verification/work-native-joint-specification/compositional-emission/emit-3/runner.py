from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent
J=D.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
B=D/sys.argv[1]; B.mkdir()
source=D/'NativeJointCompositionalEmit.lean'
lp=(D/'LEAN_PATH').read_text().strip()
files={str(source):sha(source),str(Path(__file__)):sha(Path(__file__)),str(D/'Traversal.lean.inc'):sha(D/'Traversal.lean.inc')}
for home in map(Path,lp.split(':')):
    for p in home.glob('*.lean'):
        files[str(p)]=sha(p)
    for p in home.glob('*.olean'):
        files[str(p)]=sha(p)
lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean')
files[str(lean)]=sha(lean)
(B/'source.lean').write_bytes(source.read_bytes())
(B/'runner.py').write_bytes(Path(__file__).read_bytes())
(B/'LEAN_PATH').write_text(lp+'\n')
cmd=[str(lean),'-DwarningAsError=true',str(source)]
(B/'inputs.json').write_text(json.dumps({'files':files,'command':cmd,'LEAN_PATH':lp,'scope':'Untrusted serialization and traversal only; no emitted theorem has yet been kernel checked.'},indent=2)+'\n')
start=time.monotonic()
with (B/'output.log').open('x') as log:
    p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
same=all(sha(Path(q))==h for q,h in files.items())
r={'exit_code':p.returncode,'seconds':time.monotonic()-start,'bound_inputs_unchanged':same,'source_sha256':sha(source),'inputs_sha256':sha(B/'inputs.json')}
if p.returncode==0:r['emission_sha256']=sha(D/'emission-raw.json')
(B/'result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r),flush=True);print((B/'output.log').read_text()[-16000:],flush=True)
sys.exit(0 if p.returncode==0 and same else 1)
