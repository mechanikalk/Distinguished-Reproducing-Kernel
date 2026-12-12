from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parent
module,attempt=sys.argv[1:];assert re.fullmatch('[A-Za-z][A-Za-z0-9]*',module)
B=D/attempt;B.mkdir();source=D/(module+'.lean');out=source.with_suffix('.olean')
imports=J/'finite/checkpoint/audit/imports';L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files=[Path(__file__),source,J/'finite/checkpoint/manifest.json',L/'bin/lean']
files += [p for p in imports.rglob('*') if p.is_file()]
files += list((L/'lib/lean').rglob('*.olean'))
files += [p for p in D.glob('*.olean') if p!=out]
pins={str(p):sha(p) for p in files};lp=str(D)+':'+str(imports)
(B/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');(B/'source.lean').write_bytes(source.read_bytes());(B/'helper.py').write_bytes(Path(__file__).read_bytes());(B/'LEAN_PATH').write_text(lp+'\n')
cmd=[str(L/'bin/lean'),'-DwarningAsError=true','-R',str(D),'-o',str(out),str(source)]
start=time.monotonic()
with (B/'output.log').open('x') as log:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
same=all(sha(Path(p))==h for p,h in pins.items())
r={'status':'passed' if p.returncode==0 and same else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':same,'source_sha256':sha(source)}
if p.returncode==0:r['artifact_sha256']=sha(out)
(B/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True);print((B/'output.log').read_text()[-12000:],flush=True);sys.exit(0 if r['status']=='passed' else 1)
