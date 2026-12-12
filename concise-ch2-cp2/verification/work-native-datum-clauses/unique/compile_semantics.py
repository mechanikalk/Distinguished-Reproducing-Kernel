from pathlib import Path
import subprocess,os,hashlib,json,time,sys,shutil
D=Path(__file__).resolve().parent;N=D.parent;i=sys.argv[1];p=D/'NativeUniquePairSemantics.lean';attempt=D/('attempt-'+i);attempt.mkdir(exist_ok=False);shutil.copy2(p,attempt/p.name)
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-o',str(p.with_suffix('.olean')),p.name];start=time.monotonic();before=hashlib.sha256(p.read_bytes()).hexdigest()
with (attempt/'compile.log').open('w') as log:r=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=(N/'LEAN_PATH').read_text().strip()),stdout=log,stderr=subprocess.STDOUT)
assert hashlib.sha256(p.read_bytes()).hexdigest()==before
x={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'source_sha256':before,'artifact_sha256':hashlib.sha256(p.with_suffix('.olean').read_bytes()).hexdigest() if r.returncode==0 else None};(attempt/'result.json').write_text(json.dumps(x,indent=2)+'\n');print(json.dumps(x),flush=True);print((attempt/'compile.log').read_text(),flush=True);raise SystemExit(r.returncode)
