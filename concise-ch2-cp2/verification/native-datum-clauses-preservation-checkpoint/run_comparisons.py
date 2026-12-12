from pathlib import Path
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[D/'run_comparisons.py',*sorted(D.glob('*Compare.lean')),D/'support.txt',D/'OLD_LEAN_PATH',D/'NEW_LEAN_PATH',D/'MAIN_LEAN_PATH',D/'frozen-main130-manifest.json',Q/'canonical-audit/prepare_preservation.py',Q/'canonical-source-cohort.json']
for area in ['ideal','unique','codecs','companion','canonical-candidate','canonical-preservation/frozen-main130']:
 paths += sorted(p for p in (Q/area).rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
paths += [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]
pins={str(p.relative_to(R)):sha(p) for p in paths}
assert len(list((R/'Concise').rglob('*.lean')))==129
(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Raw old5192 and all327 new prototype declaration comparisons; only structural private module prefix relocation permitted for new rows. All source/artifact bindings retained.'},indent=2)+'\n')
results=[]
for branch in ['old-main','ideal','unique-core','unique-semantics','codecs','root']:
 command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/(branch+'-Compare.lean'))]
 start=time.monotonic()
 with (D/(branch+'-Compare.log')).open('w') as log:proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=(Q/'CANONICAL_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
 for p,h in pins.items():assert sha(R/p)==h,p
 result={'branch':branch,'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':command,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':True}
 (D/(branch+'-result.json')).write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result),flush=True);print((D/(branch+'-Compare.log')).read_text()[-5000:],flush=True)
 results.append(result)
 if proc.returncode:raise SystemExit(proc.returncode)
(D/'comparison-result.json').write_text(json.dumps({'exit_code':0,'results':results,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':True},indent=2)+'\n')
