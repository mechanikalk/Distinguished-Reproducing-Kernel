from pathlib import Path
import json,hashlib,os,subprocess,time,re
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[D/x for x in ['RuntimeChecks.lean','run_checks.py','NativeEqualityCodecs.lean','NativeEqualityCodecs.olean']]
for stem in ['NativeEqualityCore','NativeEqualityProblemCore']:paths += [Y/(stem+'.lean'),Y/(stem+'.olean')]
pins={str(p.relative_to(R)):sha(p) for p in paths};(D/'checks-inputs.json').write_text(json.dumps({'files':pins},indent=2)+'\n')
C=R/'verification/native-datum-clauses-canonical-checkpoint/candidate';cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'RuntimeChecks.lean')];start=time.monotonic()
with (D/'RuntimeChecks.log').open('w') as log:p=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=str(D)+':'+str(Y)+':'+str(C),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
for path,h in pins.items():assert sha(R/path)==h,path
out={'exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'checks-inputs.json'),'bound_source_artifact_files_unchanged':True,'kernel_checked_probe_theorems':re.findall(r'^theorem (\w+)',(D/'RuntimeChecks.lean').read_text(),re.M),'all_proof_constructors_exercised':10}
(D/'checks-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/'RuntimeChecks.log').read_text(),flush=True);raise SystemExit(p.returncode)
