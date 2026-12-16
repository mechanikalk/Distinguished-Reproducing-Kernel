from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent; R=D.parents[2]; L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
module,attempt=sys.argv[1:]; A=D/'builds'/module/attempt;A.mkdir(parents=True)
source=D/(module+'.lean');artifact=A/(module+'.olean'); lp=':'.join(map(str,[D,R/'.lake/build/lib/lean',L/'lib/lean']))
cmd=[str(L/'bin/lean'),'-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)]
files={str(p):sha(p) for p in [Path(__file__),source,L/'bin/lean']}; seen=set(); pending=[source];sidecars=[]
while pending:
 p=pending.pop()
 if p in seen:continue
 seen.add(p)
 for line in p.read_text().splitlines():
  if line.startswith('import '):
   for m in line[7:].split():
    assert not m.startswith(('Mathlib','Drk'))
    rel=Path(*m.split('.')).with_suffix('.olean')
    a=next(q/rel for q in [D,R/'.lake/build/lib/lean',L/'lib/lean'] if (q/rel).is_file())
    files[str(a)]=sha(a)
    for suffix in ['.olean.private','.olean.server','.ilean','.ir']:
     q=a.with_suffix(suffix);row={'path':str(q),'exists':q.exists()}
     if q.exists():row['sha256']=sha(q);files[str(q)]=row['sha256']
     sidecars.append(row)
    src=a.with_suffix('.lean') if a.with_suffix('.lean').exists() else R/'Joint'/Path(*m.split('.')).with_suffix('.lean')
    if src.is_file():files[str(src)]=sha(src);pending.append(src)
(A/'source.lean').write_bytes(source.read_bytes());(A/'helper.py').write_bytes(Path(__file__).read_bytes())
inputs={'files':files,'sidecars':sidecars,'command':cmd,'LEAN_PATH':lp,'cwd':str(D),'scope':'Selected direct/co-located project source closure, not a complete imported-environment audit.'}
(A/'inputs.json').write_text(json.dumps(inputs,indent=2,sort_keys=True)+'\n')
t=time.monotonic()
with (A/'output.log').open('x') as f:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(p)==h for p,h in files.items()) and all(Path(x['path']).exists()==x['exists'] for x in sidecars)
r={'status':'passed' if p.returncode==0 and unchanged else 'failed','exit_code':p.returncode,'seconds':time.monotonic()-t,'inputs_sha256':sha(A/'inputs.json'),'source_sha256':sha(source),'output_log_sha256':sha(A/'output.log'),'inputs_unchanged':unchanged,'command':cmd}
if p.returncode==0:r['artifact_sha256']=sha(artifact);(D/(module+'.olean')).write_bytes(artifact.read_bytes())
(A/'result.json').write_text(json.dumps(r,indent=2,sort_keys=True)+'\n');print(json.dumps(r),flush=True);print((A/'output.log').read_text(),flush=True)
raise SystemExit(0 if r['status']=='passed' else 1)
