from pathlib import Path
import hashlib,json,os,subprocess,sys,time,shutil,re
D=Path(__file__).resolve().parent;J=D.parent;L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
module,attempt,*args=sys.argv[1:];B=D/attempt;B.mkdir();source=D/(module+'.lean');artifact=D/(module+'.olean')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
lp=str(D)+':'+str(J/'scalar-reconstruction')+':'+str(J/'operator-field-analysis')+':'+str(J/'incidence-halving')
if args and args[0]=='meaning':lp+=':'+str(J/'quarter-turn-certificate')+':'+(J/'joint-proof/specification-meaning-1/LEAN_PATH').read_text().strip()
files=[source,Path(__file__).resolve(),L/'bin/lean']
seen=set();todo=[source]
while todo:
 src=todo.pop()
 for n in re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',src.read_text(),re.M):
  if n in seen:continue
  seen.add(n);rel=Path(n.replace('.','/')+'.olean')
  imp=next((Path(root)/rel for root in (lp+':'+str(L/'lib/lean')).split(':') if (Path(root)/rel).is_file()),None)
  assert imp,n
  files.append(imp)
  if imp.parent==D:
   dep=imp.with_suffix('.lean');files.append(dep);todo.append(dep)
pins={str(p):sha(p) for p in files};shutil.copy2(source,B/'source.lean');shutil.copy2(Path(__file__).resolve(),B/'helper.py');(B/'LEAN_PATH').write_text(lp+'\n')
cmd=[str(L/'bin/lean'),'-DwarningAsError=true','-R',str(D),'-o',str(artifact),str(source)]
(B/'inputs.json').write_text(json.dumps({'files':pins,'command':cmd,'LEAN_PATH':lp,'scope':'Development strict compilation; current source/helper/toolchain and actual direct/transitive local imported dependencies bound. Full audit follows stable modules.'},indent=2)+'\n')
t=time.monotonic()
with (B/'output.log').open('x') as f:p=subprocess.run(cmd,cwd=D,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
r={'exit_code':p.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(source),'artifact_sha256':sha(artifact) if p.returncode==0 else None,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':all(sha(Path(k))==h for k,h in pins.items())};(B/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));print((B/'output.log').read_text());sys.exit(p.returncode)
