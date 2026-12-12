from pathlib import Path
import os,subprocess,time,json,hashlib,sys
D=Path(__file__).resolve().parent;R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
n=sys.argv[1];s=D/(n+'.lean');e=dict(os.environ);e['LEAN_PATH']=(D/'LEAN_PATH').read_text();e['LEAN_NUM_THREADS']='1'
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D)]
if n.startswith('Concise/'):cmd+=['-o',str(s.with_suffix('.olean'))]
cmd+=[str(s)];t=time.time();stem=n.replace('/','-')
with (D/(stem+'.log')).open('w') as f:r=subprocess.run(cmd,env=e,cwd=R,stdout=f,stderr=subprocess.STDOUT)
x={'status':'passed' if r.returncode==0 else 'failed','returncode':r.returncode,'elapsed_seconds':time.time()-t,'command':cmd,'source_sha256':hashlib.sha256(s.read_bytes()).hexdigest()}
(D/(stem+'-result.json')).write_text(json.dumps(x,indent=2)+'\n');print(json.dumps(x));print((D/(stem+'.log')).read_text());raise SystemExit(r.returncode)
