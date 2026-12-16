from pathlib import Path
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
(D/'Audit.lean').write_text((D/'audit-head.txt').read_text()+(D/'audit-tail.txt').read_text())
C=D.parent/'canonical-candidate'
cohort=D.parent/'canonical-source-cohort.json'
catalog=json.loads(cohort.read_text())['sources']
bound={C/path:digest for path,digest in catalog.items()}
bound.update({p:sha(p) for p in C.rglob('*.olean')})
for f in ['AlgebraicPhase.lean','AlgebraicPhase.olean','Audit.lean','audit-head.txt','audit-tail.txt','audit.py']:
    bound[D/f]=sha(D/f)
for p,h in bound.items():assert sha(p)==h,p
(D/'audit-inputs.json').write_text(json.dumps({str(p):h for p,h in bound.items()},indent=2)+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
started=time.monotonic()
with (D/'Audit.log').open('w') as log:
    p=subprocess.run(cmd,cwd=D,stdout=log,stderr=subprocess.STDOUT,env=dict(os.environ,
        LEAN_PATH=str(D)+':'+(D.parent/'CANONICAL_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'))
for path,h in bound.items():assert sha(path)==h,path
r={'exit_code':p.returncode,'seconds':time.monotonic()-started,'command':cmd,
    'inputs_sha256':sha(D/'audit-inputs.json'),'bound_sources_and_artifacts_unchanged':True}
(D/'Audit-result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r),flush=True);print((D/'Audit.log').read_text(),flush=True)
raise SystemExit(p.returncode)
