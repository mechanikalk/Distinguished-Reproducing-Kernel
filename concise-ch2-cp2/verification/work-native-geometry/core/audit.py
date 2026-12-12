from pathlib import Path
import hashlib,json,os,re,subprocess,time
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=D/'NativeGeometryCore.lean'
assert re.findall(r'^import\s+(.+)$',source.read_text(),re.M)==['Init']
assert re.findall(r'^import\s+(.+)$',(D/'NativeQuadranceCore.lean').read_text(),re.M)==['NativeGeometryCore']
(D/'Audit.lean').write_text((D/'audit-head.txt').read_text()+(D/'audit-tail.txt').read_text())
inputs={f:sha(D/f) for f in ['NativeGeometryCore.lean','NativeGeometryCore.olean','NativeQuadranceCore.lean','NativeQuadranceCore.olean','Audit.lean','audit-head.txt','audit-tail.txt','audit.py']}
(D/'audit-inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
start=time.monotonic()
with (D/'Audit.log').open('w') as log:
    proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=str(D),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
for path,digest in inputs.items():assert sha(D/path)==digest,path
result={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':command,
    'inputs_sha256':sha(D/'audit-inputs.json'),'all_bound_files_unchanged':True,
    'source_imports':{'NativeGeometryCore':['Init'],'NativeQuadranceCore':['NativeGeometryCore']},'source_sha256':inputs['NativeGeometryCore.lean']}
(D/'Audit-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True);print((D/'Audit.log').read_text(),flush=True)
raise SystemExit(proc.returncode)
