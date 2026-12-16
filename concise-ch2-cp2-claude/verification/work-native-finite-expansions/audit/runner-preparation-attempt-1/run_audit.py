from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;Z=D.parent;R=Z.parents[1];W=R/'verification/work-native-specification-assembly';F=R/'verification/native-kernel-return-canonical-checkpoint';C=F/'candidate'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
cohort=Z/'prototype-source-cohort.json';assert sha(cohort)=='09be65e964593e38473bb613fc88205bb09dc66581d6227568882794d7576e1e';co=read(cohort);assert co['module_count']==10 and len(co['core_modules'])==4
paths=[D/'Audit.lean',D/'audit-module-contract.json',Path(__file__),cohort,F/'manifest.json',F/'imported-modules.json',W/'assembly-build-3/result.json']
for r in co['modules']:
 for p,h in [(r['source'],r['source_sha256']),(r['artifact'],r['artifact_sha256']),(r['build_result'],r['build_result_sha256'])]:
  assert sha(R/p)==h,p;paths.append(R/p)
for stem,digest in [('NativeSpecificationAssembly.lean','89749c0197db4bd8968e37a49201ed73fc561ad39a796ef55ebf0977b10746b1'),('NativeSpecificationAssembly.olean','797e952dacb79f0500bba6d89115877e5f64407fe9c8c51663e41dad19f9ed54')]:
 assert sha(W/stem)==digest;paths.append(W/stem)
external=[p for p in (Z/'LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')]
search=[Z,W,C,*map(Path,external)];lean_path=':'.join(map(str,[D,*search]));(D/'LEAN_PATH').write_text(lean_path+'\n');paths.append(D/'LEAN_PATH')
paths+=sorted(p for p in C.rglob('*') if p.is_file())
mods=set(read(F/'imported-modules.json')))|{r['module'] for r in co['modules']}|{'NativeSpecificationAssembly'}
resolved={}
for m in sorted(mods):
 rel=Path(*m.split('.')).with_suffix('.olean');p=next((s/rel for s in search if (s/rel).is_file()),None);assert p is not None,m
 resolved[m]={'path':str(p),'sha256':sha(p)};paths.append(p)
 for suffix in ['.private','.server']:
  q=Path(str(p)+suffix)
  if q.exists():paths.append(q)
(D/'resolved-import-artifacts.json').write_text(json.dumps(resolved,indent=2)+'\n');paths.append(D/'resolved-import-artifacts.json')
pins={str(p):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'prototype_source_cohort_sha256':sha(cohort),'parent_canonical_manifest_sha256':sha(F/'manifest.json'),'scope':'Fresh all-owned audit of frozen Z10 plus separately labelled W auxiliary; all actual imports resolve to fixed Z/W or frozen complete155 and bound external artifacts. No current-main source files are changed or treated as future integration evidence.'},indent=2)+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
start=time.monotonic()
with (D/'Audit.log').open('w') as log:proc=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=lean_path,LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items())
out={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged,'main_files_written':False,'original_files_written':False}
if proc.returncode==0:
 actual=set(read(D/'imported-modules.json'));assert actual<=mods,sorted(actual-mods)
 out['all_actual_imported_modules_bound']=True
 out['outputs']={p.name:sha(p) for p in D.glob('*.json') if p.name not in ['inputs.json','Audit-result.json']}
(D/'Audit-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/'Audit.log').read_text()[-5000:],flush=True);sys.exit(0 if proc.returncode==0 and unchanged else 1)
