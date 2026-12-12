from pathlib import Path
import os,sys,subprocess,time,json
D=Path(__file__).parent;n=sys.argv[1];p=D/(n+'.lean');e=dict(os.environ);e['LEAN_PATH']=(D/'LEAN_PATH').read_text();e['LEAN_NUM_THREADS']='1';
if os.environ.get('BASELINE') == '1': e['LEAN_PATH']='/private/tmp/CH2StructuralMembershipBaseline/compiled:'+e['LEAN_PATH']
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(D/(n+'.olean')),str(p)];t=time.time()
with (D/(n.replace('/','-')+'.log')).open('w') as f:r=subprocess.run(cmd,env=e,cwd=D,stdout=f,stderr=subprocess.STDOUT)
(D/(n.replace('/','-')+'-result.json')).write_text(json.dumps({'command':cmd,'returncode':r.returncode,'elapsed_seconds':time.time()-t},indent=2)+'\n');print((D/(n.replace('/','-')+'.log')).read_text());print('EXIT',r.returncode);sys.exit(r.returncode)
