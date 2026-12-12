from pathlib import Path
import os,subprocess,time,json,sys
p=Path(__file__).parent;name=sys.argv[1];env=os.environ.copy();env['LEAN_PATH']=(p/('BASELINE_LEAN_PATH' if '--baseline' in sys.argv else 'LEAN_PATH')).read_text().strip();env['LEAN_NUM_THREADS']='4'
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true']
if '--emit' in sys.argv:cmd+=['-o',str(p/(name+'.olean'))]
cmd += [str(p/(name+'.lean'))];start=time.time()
with (p/(name+'.log')).open('w') as f:r=subprocess.run(cmd,env=env,cwd=p,stdout=f,stderr=subprocess.STDOUT)
(p/(name+'-result.json')).write_text(json.dumps({'command':cmd,'returncode':r.returncode,'elapsed_seconds':time.time()-start},indent=2)+'\n');print((p/(name+'.log')).read_text());print('exit',r.returncode)
sys.exit(r.returncode)
