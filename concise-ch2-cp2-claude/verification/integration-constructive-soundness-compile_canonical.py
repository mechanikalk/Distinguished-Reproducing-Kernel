from pathlib import Path
import os,subprocess,sys
r=Path.cwd();t=Path('/private/tmp/CH2SoundnessReduction');name=sys.argv[1] if len(sys.argv)>1 else 'ConstructiveSoundness'
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[t,Path('/private/tmp/CH2ConstructiveSoundness'),r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
args=['lean','-j4','-DwarningAsError=true']
if name=='ConstructiveSoundness':args+=['-R',str(r),'-o',str(t/'Concise/ConstructiveSoundness.olean'),str(r/'Concise/ConstructiveSoundness.lean')]
else:args+=[str(t/(name+'.lean'))]
log=t/(name+'.log')
with log.open('w') as out:cp=subprocess.run(args,env=env,stdout=out,stderr=subprocess.STDOUT)
print(name,cp.returncode);print(log.read_text()[-15000:]);sys.exit(cp.returncode)
