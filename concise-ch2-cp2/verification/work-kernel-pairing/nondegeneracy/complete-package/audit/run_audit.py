from pathlib import Path
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent;K=D.parents[1];R=K.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[D/'Audit.lean',D/'LEAN_PATH',D/'run_audit.py',D.parent/'KernelNondegeneracy.lean',D.parent/'KernelNondegeneracy.olean',D.parent/'compile-2-result.json',K/'canonical-source-cohort.json']
paths+=sorted(p for p in (K/'canonical-candidate').rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
pins={str(p.relative_to(R)):sha(p) for p in paths}
assert pins[str((D.parent/'KernelNondegeneracy.lean').relative_to(R))]=='c9939b72cd3ee1f37a2a2d61293de0e48d158bd56b45bd4602f65ef13d153005'
(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Future-only nondegeneracy module over frozen canonical119 Concise artifacts; no main caches written.'},indent=2)+'\n')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
start=time.monotonic()
with (D/'Audit.log').open('w') as log:
 proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=(D/'LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
for p,h in pins.items():assert sha(R/p)==h,p
result={'returncode':proc.returncode,'seconds':time.monotonic()-start,'command':command,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':True}
(D/'Audit-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True);print((D/'Audit.log').read_text()[-4000:],flush=True)
raise SystemExit(proc.returncode)
