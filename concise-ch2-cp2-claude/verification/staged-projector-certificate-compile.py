from pathlib import Path
import os,subprocess,json
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCertificate')
for f in (r/'.lake/build/lib/lean/Concise').iterdir():
 q=t/'Concise'/f.name
 if not q.exists():q.symlink_to(f)
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[t,r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
rows=[]
for name in ['ProjectorCertificateCoreDraft','ProjectorCertificateSemanticsDraft']:
 log=t/f'{name}.log'
 with log.open('w') as out:
  cp=subprocess.run(['lean','-j4','-DwarningAsError=true','-R',str(t),'-o',str(t/'Concise'/f'{name}.olean'),str(t/'Concise'/f'{name}.lean')],env=env,stdout=out,stderr=subprocess.STDOUT)
 rows.append({'module':name,'exit_code':cp.returncode});(t/'compile-status.json').write_text(json.dumps(rows))
 print(name,cp.returncode,flush=True)
 if cp.returncode:
  print(log.read_text()[-13000:],flush=True);raise SystemExit(cp.returncode)
