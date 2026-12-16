from pathlib import Path
import os,subprocess,sys
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCertificate');name=sys.argv[1]
paths=[t,r/'.lake/build/lib/lean']
if name!='CoreAudit':paths+=sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=':'.join(map(str,paths)))
if name=='CoreAudit':args=['lean','-j4','-DwarningAsError=true',str(t/'CoreAudit.lean')]
else:args=['lean','-j4','-DwarningAsError=true','-R',str(t),'-o',str(t/'Concise'/f'{name}.olean'),str(t/'Concise'/f'{name}.lean')]
log=t/f'{name}.log'
with log.open('w') as out:cp=subprocess.run(args,env=env,stdout=out,stderr=subprocess.STDOUT)
print(name,cp.returncode);print(log.read_text()[-10000:]);sys.exit(cp.returncode)
