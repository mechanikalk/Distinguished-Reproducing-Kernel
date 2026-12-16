from pathlib import Path
import os,subprocess,json,sys,hashlib
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCertificateIntegration')
mods=sys.argv[1:] or ['TraceProjectorData','ProjectorCertificateCore','ProjectorCertificateSemantics','TraceProjectors','GenericTraceProjectors','ProjectorCertificateSolution']
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[t,r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
status=t/'compile-status.json';rows=json.loads(status.read_text()) if status.exists() else []
for name in mods:
 for p in (t/'Concise').glob(name+'.*'):
  if p.is_symlink():p.unlink()
 source=r/'Concise'/f'{name}.lean';log=t/f'{name}.log'
 with log.open('w') as out:
  cp=subprocess.run(['lean','-j4','-DwarningAsError=true','-o',str(t/'Concise'/f'{name}.olean'),str(source)],env=env,stdout=out,stderr=subprocess.STDOUT)
 rows.append({'module':name,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit_code':cp.returncode,'log':str(log)})
 status.write_text(json.dumps(rows,indent=2));print(name,cp.returncode,flush=True)
 if cp.returncode:
  print(log.read_text()[-12000:],flush=True);raise SystemExit(cp.returncode)
