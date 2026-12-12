from pathlib import Path
import subprocess,os,sys,json,time
D=Path('/private/tmp/CH2SoundnessConsumers');T=Path('/private/tmp/CH2SoundnessConsumersReview')
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');name=sys.argv[1]
env=dict(os.environ,LEAN_PATH=(D/'LEAN_PATH').read_text().strip())
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-j4','-DwarningAsError=true',str(T/(name+'.lean'))]
t=time.monotonic()
with (T/(name+'.log')).open('w') as out:p=subprocess.run(cmd,cwd=R,env=env,stdout=out,stderr=subprocess.STDOUT)
(T/(name+'-status.json')).write_text(json.dumps({'exit_code':p.returncode,'seconds':time.monotonic()-t,'command':cmd},indent=2)+'\n')
print(name,p.returncode);print((T/(name+'.log')).read_text()[-8000:]);sys.exit(p.returncode)
