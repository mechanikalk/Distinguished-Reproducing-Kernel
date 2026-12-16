from pathlib import Path
import os,subprocess,json,sys,hashlib
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCovariance');env=dict(os.environ,LEAN_PATH=':'.join(map(str,[t,r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
checks=[('ProjectorCovariance',['-o',str(t/'Concise/ProjectorCovariance.olean'),str(r/'Concise/ProjectorCovariance.lean')]),('PreservationAudit',[str(t/'PreservationAudit.lean')]),('CanonicalAudit',[str(t/'CanonicalAudit.lean')])]
rows=[]
for name,args in checks:
 log=t/f'{name}.log'
 with log.open('w') as out:cp=subprocess.run(['lean','-j4','-DwarningAsError=true',*args],env=env,stdout=out,stderr=subprocess.STDOUT)
 rows.append({'name':name,'exit_code':cp.returncode,'log':str(log)});(t/'canonical-status.json').write_text(json.dumps(rows,indent=2)+'\n');print(name,cp.returncode,flush=True)
 if cp.returncode:print(log.read_text()[-15000:],flush=True);sys.exit(cp.returncode)
