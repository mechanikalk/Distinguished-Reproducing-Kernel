from pathlib import Path
import os,subprocess,json,sys,hashlib
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCertificateIntegration')
paths=[t,r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))]
rows=[]
for name in ['CoreAudit','ProjectorCertificateCoreDraft','ProjectorCertificateSemanticsDraft','ProjectorCertificateSolutionDraft','TraceProjectorDraft','SignatureAudit','Audit']:
 pths=paths[:2] if name=='CoreAudit' else paths
 env=dict(os.environ,LEAN_PATH=':'.join(map(str,pths)))
 args=['lean','-j4','-DwarningAsError=true']
 if name.endswith('Draft'):
  args+=['-R',str(t),'-o',str(t/'Concise'/f'{name}.olean'),str(t/'Concise'/f'{name}.lean')]
 else:args+=[str(t/f'{name}.lean')]
 log=t/f'{name}.log'
 with log.open('w') as out:cp=subprocess.run(args,env=env,stdout=out,stderr=subprocess.STDOUT)
 rows.append({'name':name,'exit_code':cp.returncode,'log':str(log)})
 (t/'verify-status.json').write_text(json.dumps(rows,indent=2));print(name,cp.returncode,flush=True)
 if cp.returncode:print(log.read_text()[-15000:],flush=True);sys.exit(cp.returncode)
print('ALL VERIFICATION PASSED',flush=True)
