from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
attempt=sys.argv[1]
source=D/'AlgebraicPhase.lean'
before=sha(source)
cohort=D.parent/'canonical-source-cohort.json'
cohort_before=sha(cohort)
catalog=json.loads(cohort.read_text())['sources']
candidate=D.parent/'canonical-candidate'
bound={candidate/path:digest for path,digest in catalog.items()}
bound.update({p:sha(p) for p in candidate.rglob('*.olean')})
for path,digest in bound.items():
    assert sha(path)==digest,path
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
    '-DwarningAsError=true','-R',str(D),'-o',str(D/'AlgebraicPhase.olean'),str(source)]
start=time.monotonic()
with (D/f'compile-{attempt}.log').open('w') as log:
    p=subprocess.run(command,cwd=D,env=dict(os.environ,
        LEAN_PATH=(D.parent/'CANONICAL_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),
        stdout=log,stderr=subprocess.STDOUT)
assert sha(source)==before and sha(cohort)==cohort_before
for path,digest in bound.items():
    assert sha(path)==digest,path
result={'exit_code':p.returncode,'seconds':time.monotonic()-start,'source_sha256':before,
    'fixed119_cohort_sha256':cohort_before,'fixed119_sources_and_artifacts_unchanged':True,
    'bound_fixed119_files':len(bound),'command':command}
(D/f'compile-{attempt}-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True)
print((D/f'compile-{attempt}.log').read_text(),flush=True)
raise SystemExit(p.returncode)
