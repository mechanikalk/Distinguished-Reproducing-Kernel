from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:];B=D/attempt;B.mkdir()
source=D/(module+'.lean');artifact=source.with_suffix('.olean')
base=(J/'joint-proof/soundness-build-1/LEAN_PATH').read_text().strip().split(':')
private=[D,J/'quarter-turn-certificate',J/'joint-proof',J/'boolean-checker',J/'certificates',J/'finite',J/'rules',J/'normalization',J/'algebra',J/'extensions',J/'logic',J/'elaboration',J,J/'model',J/'rows']
folders=private+[R/'verification/native-finite-expansion-canonical-checkpoint/candidate']+[Path(p) for p in base if '/verification/' not in p]
folders=list(dict.fromkeys(folders));resolved={};files={str(Path(__file__)):sha(Path(__file__)),str(source):sha(source)}
for home in folders:
 for p in sorted(home.glob('*.olean')) if home in private else sorted(home.rglob('*.olean')):
  rel=str(p.relative_to(home))
  if rel in resolved or p==artifact:continue
  resolved[rel]=str(p)
  for q in [p,Path(str(p)+'.private'),Path(str(p)+'.server'),p.with_suffix('.lean')]:
   if q.is_file():files[str(q)]=sha(q)
lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean');files[str(lean)]=sha(lean)
lp=':'.join(map(str,folders));cmd=[str(lean),'-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)]
(B/'source.lean').write_bytes(source.read_bytes());(B/'helper.py').write_bytes(Path(__file__).read_bytes());(B/'LEAN_PATH').write_text(lp+'\n')
(B/'inputs.json').write_text(json.dumps({'files':files,'resolved_primary_artifacts':resolved,'command':cmd,'scope':'Exact generic meaning of closed operator existence certificate under explicit complex interpretation; no scalar root or primitive foundation claim.'},indent=2)+'\n')
start=time.monotonic()
with (B/'compile.log').open('x') as log:r=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=log,stderr=subprocess.STDOUT)
same=all(sha(Path(p))==h for p,h in files.items());out={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':same,'source_sha256':sha(source)}
if r.returncode==0:out['artifact_sha256']=sha(artifact)
(B/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((B/'compile.log').read_text()[-10000:]);sys.exit(0 if r.returncode==0 and same else 1)
