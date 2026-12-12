from pathlib import Path
import os,subprocess,sys
r=Path.cwd();t=Path('/private/tmp/CH2ProjectorCovariance');name=sys.argv[1] if len(sys.argv)>1 else 'ProjectorCovarianceDraft'
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[t,r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
args=['lean','-j4','-DwarningAsError=true']
if name=='ProjectorCovarianceDraft':args+=['-R',str(t),'-o',str(t/'Concise'/f'{name}.olean'),str(t/'Concise'/f'{name}.lean')]
else:args+=[str(t/f'{name}.lean')]
log=t/f'{name}.log'
with log.open('w') as out:cp=subprocess.run(args,env=env,stdout=out,stderr=subprocess.STDOUT)
print(name,cp.returncode);print(log.read_text()[-20000:]);sys.exit(cp.returncode)
