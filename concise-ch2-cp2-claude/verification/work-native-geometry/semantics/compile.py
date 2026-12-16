from pathlib import Path
import subprocess,os,json,time,hashlib,sys
D=Path(__file__).resolve().parent;P=D.parent
stem=sys.argv[1] if len(sys.argv)>1 else 'NativeGeometrySemantics';n=sys.argv[2] if len(sys.argv)>2 else '1'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=D/(stem+'.lean');digest=sha(source)
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(D/(stem+'.olean')),str(source)]
start=time.monotonic()
with (D/(stem+'-compile-'+n+'.log')).open('w') as log:p=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=(P/'LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
assert sha(source)==digest
r={'exit_code':p.returncode,'seconds':time.monotonic()-start,'source_sha256':digest,'command':command}
(D/(stem+'-compile-'+n+'-result.json')).write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r),flush=True);print((D/(stem+'-compile-'+n+'.log')).read_text(),flush=True)
raise SystemExit(p.returncode)
