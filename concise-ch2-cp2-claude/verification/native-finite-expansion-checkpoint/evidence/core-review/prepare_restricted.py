from pathlib import Path
import hashlib,json,re,shutil
D=Path(__file__).resolve().parent;Z=D.parent;R=Z.parents[1];C=R/'verification/native-kernel-return-canonical-checkpoint';F=D/'forest'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not F.exists(),'Preserve each build forest'
cohort=read(Z/'prototype-source-cohort.json');assert sha(Z/'prototype-source-cohort.json')=='09be65e964593e38473bb613fc88205bb09dc66581d6227568882794d7576e1e'
assert sha(C/'manifest.json')=='87fe2d5a1b3cdad390aca257f28250a2447351d7b3f185a0a16eedaef21405e9'
cm=read(C/'manifest.json');roots=cohort['core_modules'];assert set(roots)=={'NativeAdjointKernelCore','NativeFiniteSumCore','NativeFiniteSumCodecs','NativeExpansionCore'}
records={r['module']:r for r in cohort['modules']};seen={};order=[]
def visit(module):
 if module in seen:return
 assert module in roots or module.startswith('Concise.'),module
 if module in roots:
  record=records[module];source=R/record['source'];assert sha(source)==record['source_sha256'];artifact=R/record['artifact'];assert sha(artifact)==record['artifact_sha256']
 else:
  rel='candidate/'+module.replace('.','/')+'.lean';source=C/rel;artifact=source.with_suffix('.olean');assert sha(source)==cm['files'][rel] and sha(artifact)==cm['files'][rel.removesuffix('.lean')+'.olean']
 text=source.read_text();imports=[]
 for line in text.splitlines():
  if line.startswith('import '):imports+=line.removeprefix('import ').split('--')[0].split()
 seen[module]={'source':str(source),'source_sha256':sha(source),'artifact':str(artifact),'artifact_sha256':sha(artifact),'imports':imports}
 for dep in imports:
  if dep.startswith(('Init','Std','Lean')):continue
  visit(dep)
 order.append(module)
for root in roots:visit(root)
F.mkdir()
for module,r in seen.items():
 dest=F/(module.replace('.','/')+'.lean');dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(r['source'],dest)
 if module not in roots:shutil.copyfile(r['artifact'],dest.with_suffix('.olean'))
assert not any(m.startswith(('Mathlib','Drk')) for m in seen)
inputs={'status':'prepared-restricted-core-forest','source_cohort_sha256':sha(Z/'prototype-source-cohort.json'),'canonical155_manifest_sha256':sha(C/'manifest.json'),'root_modules':roots,'module_records':seen,'build_order':[m for m in order if m in roots],'copied_dependency_modules':[m for m in order if m not in roots],'search_path':str(F),'external_libraries_allowed':'Only Lean toolchain standard libraries (Init/Std/Lean); no project, Mathlib, or Drk library directories.'}
(D/'restricted-inputs.json').write_text(json.dumps(inputs,indent=2)+'\n');print(json.dumps({'modules':len(seen),'root_build_order':inputs['build_order'],'dependencies':inputs['copied_dependency_modules']},indent=2))
