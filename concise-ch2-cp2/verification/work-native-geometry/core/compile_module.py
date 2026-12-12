from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
attempt=sys.argv[1]
stem=sys.argv[2] if len(sys.argv)>2 else 'NativeGeometryCore'
source=D/(stem+'.lean')
before=sha(source)
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
    '-DwarningAsError=true','-R',str(D),'-o',str(D/(stem+'.olean')),str(source)]
start=time.monotonic()
with (D/f'{stem}-compile-{attempt}.log').open('w') as log:
    proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=str(D),LEAN_NUM_THREADS='1'),
        stdout=log,stderr=subprocess.STDOUT)
assert sha(source)==before
result={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'source_sha256':before,
    'command':command,'source_unchanged':True,
    'artifact_sha256':sha(D/(stem+'.olean')) if proc.returncode==0 else None}
(D/f'{stem}-compile-{attempt}-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True);print((D/f'{stem}-compile-{attempt}.log').read_text(),flush=True)
raise SystemExit(proc.returncode)
