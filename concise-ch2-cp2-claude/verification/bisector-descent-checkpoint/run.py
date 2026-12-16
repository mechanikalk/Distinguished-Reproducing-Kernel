from pathlib import Path
import os,subprocess,time,json,sys
D=Path(__file__).resolve().parent
stem=sys.argv[1];draft=len(sys.argv)>2 and sys.argv[2]=='draft'
env=os.environ.copy();env['LEAN_PATH']=(D/('DRAFT_LEAN_PATH' if draft else 'LEAN_PATH')).read_text().strip();env['LEAN_NUM_THREADS']='1'
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-o',str(D/(stem+'.olean')),str(D/(stem+'.lean'))]
t=time.time()
with (D/(stem+'.log')).open('w') as f:r=subprocess.run(cmd,cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT)
(D/(stem+'-result.json')).write_text(json.dumps({'command':cmd,'returncode':r.returncode,'elapsed_seconds':time.time()-t},indent=2)+'\n')
print((D/(stem+'.log')).read_text());print('EXIT',r.returncode);sys.exit(r.returncode)
