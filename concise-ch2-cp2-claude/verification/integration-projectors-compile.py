from pathlib import Path
import os,subprocess,json,hashlib,datetime
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorIntegration');names=['TraceProjectors','GenericTraceProjectors','ClosedProjectorCycles']
for f in (r/'.lake/build/lib/lean/Concise').iterdir():
 q=t/'Concise'/f.name
 if not q.exists():q.symlink_to(f)
for name in names:
 for q in (t/'Concise').glob(name+'.*'):
  if q.is_symlink():q.unlink()
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[t,r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
rows=[]
for name in names:
 source=r/'Concise'/f'{name}.lean';log=t/f'{name}.log';target=t/'Concise'/f'{name}.olean'
 with log.open('w') as out:
  cp=subprocess.run(['lean','-j4','-DwarningAsError=true','-o',str(target),str(source)],env=env,stdout=out,stderr=subprocess.STDOUT)
 rows.append({'module':'Concise.'+name,'exit_code':cp.returncode,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'log':str(log),'output':str(target)})
 (t/'compile-status.json').write_text(json.dumps(rows,indent=2))
 print(name,cp.returncode,flush=True)
 if cp.returncode:
  print(log.read_text()[-12000:],flush=True);raise SystemExit(cp.returncode)
print('All sequential strict compiles passed',flush=True)
