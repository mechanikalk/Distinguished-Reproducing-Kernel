from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:];assert re.fullmatch('NativeJoint[A-Za-z]+',module);assert re.fullmatch('[a-z0-9-]+',attempt)
B=D/attempt;B.mkdir();source=D/(module+'.lean');artifact=source.with_suffix('.olean')
base=(J/'certificates/finite-adjoint-concrete-build-1/LEAN_PATH').read_text().strip().split(':')
private=[D,J/'boolean-proof-codecs',J/'boolean-checker',J/'extended-codecs',J/'rule-codecs',J/'joint-proof',J/'certificates',J/'finite',J/'rules',J/'algebra',J/'normalization',J/'extensions',J/'elaboration',J/'logic',J,J/'model',J/'rows']
folders=private+[R/'verification/native-finite-expansion-canonical-checkpoint/candidate']+[Path(p) for p in base if '/verification/' not in p and '/.lake/build/lib/lean' not in p.replace('/.lake/packages/','/external/')]
# Retain all external package roots, exclude mutable main .lake output.
folders=private+[R/'verification/native-finite-expansion-canonical-checkpoint/candidate']+[Path(p) for p in base if '/verification/' not in p and Path(p)!=R/'.lake/build/lib/lean']
folders=list(dict.fromkeys(folders));files={str(Path(__file__)):sha(Path(__file__)),str(source):sha(source)};resolved={}
for home in folders:
 for p in sorted(home.rglob('*.olean')) if home not in private else sorted(home.glob('*.olean')):
  rel=p.relative_to(home)
  if str(rel) in resolved:continue
  resolved[str(rel)]=str(p)
  for q in [p,Path(str(p)+'.private'),Path(str(p)+'.server'),p.with_suffix('.lean')]:
   if q.is_file():files[str(q)]=sha(q)
lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean');files[str(lean)]=sha(lean);lp=':'.join(map(str,folders));cmd=[str(lean),'-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)]
# Output artifact is not an input even when retrying this source.
for ext in ['.olean','.olean.private','.olean.server']:files.pop(str(source.with_suffix(ext)),None)
(B/'source.lean').write_bytes(source.read_bytes());(B/'helper.py').write_bytes(Path(__file__).read_bytes());(B/'LEAN_PATH').write_text(lp+'\n');(B/'inputs.json').write_text(json.dumps({'files':files,'resolved_primary_artifacts':resolved,'command':cmd,'scope':'Private strict semantic build, complete frozen166 Concise root before external packages; no main build or writes.'},indent=2)+'\n');start=time.monotonic()
with (B/'compile.log').open('x') as f:r=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in files.items());out={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':unchanged,'source_sha256':sha(source)}
if r.returncode==0:out['artifact_sha256']=sha(artifact)
(B/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((B/'compile.log').read_text()[-14000:]);sys.exit(0 if r.returncode==0 and unchanged else 1)
