from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parent;L=J/'logic';E=J/'elaboration';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:];assert re.fullmatch('[A-Za-z][A-Za-z0-9]*',module);assert re.fullmatch('[A-Za-z0-9-]+',attempt)
B=D/attempt;B.mkdir();source=D/(module+'.lean');artifact=source.with_suffix('.olean')
paths=[Path(__file__),source,J/'NativeJointSyntax.lean',J/'NativeJointSyntax.olean',E/'generic-source-cohort.json']
for folder in [L,E,D]:
 paths.extend(p for p in folder.iterdir() if p.is_file() and p.suffix in {'.lean','.olean'} and p!=artifact)
pins={str(p):sha(p) for p in paths};(B/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');(B/'source.lean').write_bytes(source.read_bytes())
lp=':'.join(map(str,[D,L,E,J]));(B/'LEAN_PATH').write_text(lp+'\n');cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)];start=time.monotonic()
with (B/'compile.log').open('w') as f:r=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items());result={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':unchanged,'source_sha256':sha(source)}
if r.returncode==0:result['artifact_sha256']=sha(artifact)
(B/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));print((B/'compile.log').read_text());sys.exit(0 if r.returncode==0 and unchanged else 1)
