"""Strictly build one root-owned private module with immutable attempt evidence."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
N=Path(__file__).resolve().parent;R=N.parents[1]
module,attempt=sys.argv[1:]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*',module)
assert re.fullmatch(r'[a-zA-Z0-9-]+',attempt)
source=N/'companion'/(module+'.lean');D=N/'companion'/attempt
D.mkdir();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[source,N/'LEAN_PATH',Path(__file__)]
for area in ['ideal','unique','codecs','companion']:
    paths += [p for p in (N/area).glob('*') if p.is_file() and p.suffix in ['.lean','.olean'] and p!=source and p!=source.with_suffix('.olean')]
pins={str(p.relative_to(R)):sha(p) for p in paths}
main=json.loads((N/'status.json').read_text())['baseline_sources']
assert all(sha(R/p)==h for p,h in main.items())
(D/'source.lean').write_bytes(source.read_bytes())
(D/'inputs.json').write_text(json.dumps({'files':pins,'main_sources':main},indent=2)+'\n')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-o',str(source.with_suffix('.olean')),str(source)]
started=time.monotonic()
with (D/'compile.log').open('w') as log:
    proc=subprocess.run(command,cwd=source.parent,env=dict(os.environ,LEAN_PATH=(N/'LEAN_PATH').read_text().strip()),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(R/p)==h for p,h in pins.items()) and all(sha(R/p)==h for p,h in main.items())
result={'exit_code':proc.returncode,'seconds':time.monotonic()-started,'command':command,'bound_sources_artifacts_and_main_unchanged':unchanged,'source_sha256':sha(source),'inputs_sha256':sha(D/'inputs.json')}
if proc.returncode==0:result['artifact_sha256']=sha(source.with_suffix('.olean'))
(D/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True)
print((D/'compile.log').read_text()[-6000:],flush=True)
sys.exit(0 if proc.returncode==0 and unchanged else 1)
