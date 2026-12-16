from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;J=D.parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();stem=sys.argv[1];n=sys.argv[2];B=D/(stem+'-build-'+n);assert not B.exists();B.mkdir()
paths=[D/(stem+'.lean'),J/'NativeJointSyntax.lean',J/'NativeJointSyntax.olean',J/'design.md',Path(__file__)];paths+=[p for p in D.glob('*.olean') if p.stem!=stem]
pins={str(p):sha(p) for p in paths};(B/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Private generic intrinsic typing/evaluation; syntax formation is separate from truth and proof acceptance.'},indent=2)+'\n');(B/(stem+'.lean')).write_bytes((D/(stem+'.lean')).read_bytes())
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(D/(stem+'.olean')),str(D/(stem+'.lean'))];start=time.monotonic()
with (B/'build.log').open('w') as log:r=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=str(D)+':'+str(J),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
x={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':all(sha(Path(p))==h for p,h in pins.items())}
if r.returncode==0:x['artifact_sha256']=sha(D/(stem+'.olean'))
(B/'result.json').write_text(json.dumps(x,indent=2)+'\n');print(json.dumps(x));print((B/'build.log').read_text());sys.exit(r.returncode)
