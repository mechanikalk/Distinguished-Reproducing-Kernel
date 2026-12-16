from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];S=R/'verification/native-finite-expansion-canonical-checkpoint/candidate';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:];assert re.fullmatch('NativeJoint[A-Za-z]+',module);assert re.fullmatch('[a-z0-9-]+',attempt)
B=D/attempt;B.mkdir();source=D/(module+'.lean');artifact=source.with_suffix('.olean')
folders=[D,J/'extended-codecs',J/'rules',J/'normalization',J/'algebra',J/'finite',J/'extensions',J/'logic',J/'elaboration',J,S]
files={str(Path(__file__)):sha(Path(__file__)),str(source):sha(source)};seen=set();modules=[]
def visit(name):
 if name in seen or name=='Init':return
 seen.add(name);assert not name.startswith(('Mathlib','Drk')),name
 rel=Path(name.replace('.','/'));home=next((p for p in folders if (p/rel.with_suffix('.olean')).is_file()),None);assert home,name
 p=home/rel.with_suffix('.lean');assert p.is_file(),p
 for q in [p,p.with_suffix('.olean'),Path(str(p.with_suffix('.olean'))+'.private'),Path(str(p.with_suffix('.olean'))+'.server')]:
  if q.is_file():files[str(q)]=sha(q)
 modules.append({'module':name,'source':str(p),'artifact':str(p.with_suffix('.olean'))})
 for m in re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',p.read_text(),re.M):visit(m)
for m in re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',source.read_text(),re.M):visit(m)
lean='/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean';files[lean]=sha(Path(lean));lp=':'.join(map(str,folders));cmd=[lean,'-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)]
(B/'source.lean').write_bytes(source.read_bytes());(B/'helper.py').write_bytes(Path(__file__).read_bytes());(B/'LEAN_PATH').write_text(lp+'\n');(B/'inputs.json').write_text(json.dumps({'files':files,'resolved_local_modules':modules,'command':cmd,'scope':'Exact recursively discovered Init/local import forest. No Mathlib/Drk import or main build.'},indent=2)+'\n');start=time.monotonic()
with (B/'compile.log').open('x') as f:r=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in files.items());out={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':unchanged,'source_sha256':sha(source)}
if r.returncode==0:out['artifact_sha256']=sha(artifact)
(B/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((B/'compile.log').read_text()[-14000:]);sys.exit(0 if r.returncode==0 and unchanged else 1)
