from pathlib import Path
import hashlib,json,os,subprocess,sys,time,shutil
D=Path(__file__).resolve().parent;J=D.parent;L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
module,attempt,*args=sys.argv[1:];B=D/attempt;B.mkdir();source=D/(module+'.lean');artifact=D/(module+'.olean')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
lp=str(D)
if args and args[0]=='meaning':lp+=':'+(J/'quarter-turn-certificate/meaning-build-1/LEAN_PATH').read_text().strip()
files=[source,D/'build.py',L/'bin/lean']+[p for p in D.glob('*.olean') if p!=artifact]
pins={str(p):sha(p) for p in files};shutil.copy2(source,B/'source.lean');shutil.copy2(D/'build.py',B/'helper.py');(B/'LEAN_PATH').write_text(lp+'\n')
cmd=[str(L/'bin/lean'),'-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)]
(B/'inputs.json').write_text(json.dumps({'files':pins,'command':cmd,'LEAN_PATH':lp,'scope':'Development strict compilation; current source/helper/toolchain/local compiled dependencies bound. Full audit follows stable modules.'},indent=2)+'\n')
t=time.monotonic()
with (B/'output.log').open('x') as f:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
r={'exit_code':p.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(source),'artifact_sha256':sha(artifact) if p.returncode==0 else None,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':all(sha(Path(k))==h for k,h in pins.items())};(B/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));print((B/'output.log').read_text());sys.exit(p.returncode)
