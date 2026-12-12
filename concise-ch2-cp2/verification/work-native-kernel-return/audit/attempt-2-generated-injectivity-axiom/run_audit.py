from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];C=R/'verification/native-datum-clauses-canonical-checkpoint/candidate'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert sha(Y/'prototype-source-cohort.json')=='a38f43cdf3c29d6bb8e0fb2e5dcbabc701517edc7856e44d24d8f548315ba7b2'
c=read(Y/'prototype-source-cohort.json');paths=[D/'Audit.lean',Path(__file__),Y/'prototype-source-cohort.json',Y/'LEAN_PATH']
for r in c['modules']:
 for p,h in [(r['source'],r['source_sha256']),(r['artifact'],r['artifact_sha256'])]:assert sha(R/p)==h;paths.append(R/p)
paths+=sorted(p for p in C.rglob('*') if p.is_file())
# Resolve every Concise module directly from the frozen complete140 package.
external=[p for p in (Y/'LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')]
lean_path=':'.join([str(D),str(Y/'frame'),str(Y/'codecs'),str(Y),str(C),*external])
(D/'LEAN_PATH').write_text(lean_path+'\n');paths.append(D/'LEAN_PATH')
pins={str(p.relative_to(R)):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'cohort_sha256':sha(Y/'prototype-source-cohort.json')},indent=2)+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
start=time.monotonic()
with (D/'Audit.log').open('w') as log:
 proc=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=lean_path,LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(R/p)==h for p,h in pins.items())
out={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged}
if proc.returncode==0:
 out.update({n+'_sha256':sha(D/n) for n in ['compiled-inventory.json','full-graph.json','owned-axioms.json','historical-supplier-inventory.json','imported-modules.json']})
(D/'Audit-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/'Audit.log').read_text()[-8000:],flush=True);sys.exit(0 if proc.returncode==0 and unchanged else 1)
