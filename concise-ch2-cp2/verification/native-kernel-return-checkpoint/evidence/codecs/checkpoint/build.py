from pathlib import Path
import json,hashlib,os,subprocess,time
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
i=1
while (D/f'build-{i}').exists():i+=1
B=D/f'build-{i}';B.mkdir();source=D/'NativeEqualityCodecs.lean';(B/'source.lean').write_bytes(source.read_bytes())
paths=[source,D/'build.py',Y/'LEAN_PATH']
for stem in ['NativeEqualityCore','NativeEqualityProblemCore']:
 paths += [Y/(stem+'.lean'),Y/(stem+'.olean')]
C=R/'verification/native-datum-clauses-canonical-checkpoint/candidate'
paths += sorted(p for p in C.rglob('*') if p.is_file())
pins={str(p.relative_to(R)):sha(p) for p in paths};(B/'inputs.json').write_text(json.dumps({'files':pins},indent=2)+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(D/'NativeEqualityCodecs.olean'),str(source)];start=time.monotonic()
with (B/'compile.log').open('w') as log:p=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=str(D)+':'+str(Y)+':'+str(C),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
for path,h in pins.items():assert sha(R/path)==h,path
out={'exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_source_artifact_files_unchanged':True,'source_sha256':sha(source)}
if p.returncode==0:out['artifact_sha256']=sha(D/'NativeEqualityCodecs.olean')
(B/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((B/'compile.log').read_text(),flush=True);raise SystemExit(p.returncode)
