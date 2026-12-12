from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys, time
D=Path(__file__).resolve().parent; J=D.parent
tag,mod=sys.argv[1:]; B=D/tag; assert not B.exists(); B.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=D/(mod+'.lean'); out=D/(mod+'.olean')
lp=str(D)+':'+str(J/'structural-checker')+':'+(J/'proof-expansion/literal-data-build-1/LEAN_PATH').read_text().strip()
files={str(p):sha(p) for folder in [D,J/'structural-checker',J/'algebra',J/'elaboration',J/'logic',J/'extensions',J/'certificates',J/'finite',J/'rules',J/'normalization',J/'boolean-checker'] for p in folder.glob('*') if p.suffix in {'.lean','.olean'}}
files[str(D/'build_benchmark.py')]=sha(D/'build_benchmark.py'); files.pop(str(out),None)
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(out),str(src)]
(B/'inputs.json').write_text(json.dumps({'files':files,'command':cmd,'LEAN_PATH':lp},indent=2)+'\n')
(B/'LEAN_PATH').write_text(lp+'\n'); shutil.copy2(src,B/'source.lean'); shutil.copy2(D/'build_benchmark.py',B/'build.py')
t=time.monotonic()
with (B/'output.log').open('x') as f:r=subprocess.run(cmd,env={**os.environ,'LEAN_PATH':lp},cwd=D,stdout=f,stderr=subprocess.STDOUT)
same=all(sha(Path(k))==v for k,v in files.items())
res={'status':'passed' if r.returncode==0 and same else 'failed','exit_code':r.returncode,'seconds':time.monotonic()-t,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':same,'source_sha256':sha(src),'artifact_sha256':sha(out) if r.returncode==0 else None}
(B/'result.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res));print((B/'output.log').read_text()[-14000:]);sys.exit(0 if res['status']=='passed' else 1)
