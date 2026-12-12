"""Snapshot private imports, bind exact strict build, then probe actual imported artifacts."""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,time
A=Path(__file__).resolve().parent;J=A.parent;D=J/'joint-proof';R=J.parents[1]
B=D/'specification-meaning-1';L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
assert not (A/'preparation.json').exists()
b=read(B/'result.json');assert b['exit_code']==0 and b['bound_inputs_unchanged']
assert sha(B/'inputs.json')==b['inputs_sha256']
source=D/'NativeJointSpecificationMeaning.lean';artifact=source.with_suffix('.olean')
assert sha(source)==b['source_sha256']==sha(B/'source.lean');assert sha(artifact)==b['artifact_sha256']
strict=read(B/'inputs.json');current=[];drift=[]
for p,h in strict['files'].items():
 if Path(p).is_file() and sha(Path(p))==h:current.append(p)
 else:drift.append(p)
assert not drift,drift
folders=[Path(x) for x in (B/'LEAN_PATH').read_text().strip().split(':')]
assert all('/physics/fpl/v2' not in str(p) for p in folders)
private=[p for p in folders if '.lake/' not in str(p) and p!=L/'lib/lean']
external=[p for p in folders if p not in private]
F=A/'imports';F.mkdir();origins={};todo=['NativeJointSpecificationMeaning'];seen=set()
while todo:
 name=todo.pop()
 if name in seen:continue
 seen.add(name);rel=Path(name.replace('.','/')+'.olean')
 art=next((p/rel for p in folders if (p/rel).is_file()),None)
 assert art,name
 if not any(art.is_relative_to(p) for p in private):continue
 src=art.with_suffix('.lean');assert src.is_file(),src
 for p in [src,art]:
  dest=F/rel.with_suffix(p.suffix);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dest)
  origins[str(dest)]={'origin':str(p),'sha256':sha(p)}
 todo+=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',src.read_text(),re.M)
lp=':'.join(map(str,[F,*external]));(A/'LEAN_PATH').write_text(lp+'\n')
shutil.copytree(B,A/'source-builds'/B.name)
probe=[str(L/'bin/lean'),'-DwarningAsError=true',str(A/'ImportProbe.lean')]
t=time.monotonic()
with (A/'probe.log').open('x') as f:p=subprocess.run(probe,cwd=A,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
write(A/'probe-result.json',{'exit_code':p.returncode,'seconds':time.monotonic()-t,'command':probe});assert p.returncode==0
actual=read(A/'probe-imported-modules.json');resolved=[];files={}
for name in actual:
 rel=Path(name.replace('.','/')+'.olean');art=next((home/rel for home in [F,*external] if (home/rel).is_file()),None);assert art,name
 entry={'module':name,'artifact':str(art),'artifact_sha256':sha(art)};files[str(art)]=entry['artifact_sha256']
 candidates=[art.with_suffix('.lean')]
 st=str(art)
 if '/.lake/build/lib/lean/' in st:candidates.append(Path(st.replace('/.lake/build/lib/lean/','/')).with_suffix('.lean'))
 if art.is_relative_to(L/'lib/lean'):candidates.append(L/'src/lean'/rel.with_suffix('.lean'))
 src=next((p for p in candidates if p.is_file()),None)
 if src:entry.update(source=str(src),source_sha256=sha(src));files[str(src)]=entry['source_sha256']
 resolved.append(entry)
for dest,info in origins.items():
 assert sha(Path(dest))==info['sha256']==sha(Path(info['origin']))
 files[dest]=info['sha256'];files[info['origin']]=info['sha256']
for p in [L/'bin/lean',A/'Audit.lean',A/'ImportProbe.lean',A/'collector-provenance.json',A/'prepare.py',A/'LEAN_PATH',*B.iterdir(),*(A/'source-builds'/B.name).iterdir()]:
 if p.is_file():files[str(p)]=sha(p)
write(A/'resolved-probe-imports.json',resolved)
write(A/'preparation.json',{'status':'passed','strict_build_result_sha256':sha(B/'result.json'),'source_sha256':sha(source),'artifact_sha256':sha(artifact),'strict_build_all_original_pins_current':True,'strict_build_pins':len(current),'private_modules':len(origins)//2,'origins':origins,'files':files,'import_count':len(actual),'scope':'One final semantic module. Private imports isolated; all actual imported primary artifacts and available sources bound before ownership audit. Standard library/Mathlib dependencies retained explicitly.'})
print(json.dumps({'status':'passed','private_modules':len(origins)//2,'actual_imports':len(actual),'bound_files':len(files)}),flush=True)
