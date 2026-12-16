from pathlib import Path
import json,hashlib,os,subprocess,time,sys
T=Path(__file__).resolve().parent;R=T.parents[1];C=T/'candidate';D=T/'build';D.mkdir(exist_ok=True);F=R/'verification/native-kernel-return-canonical-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
co=read(T/'canonical-source-cohort.json');assert co['source_count']==166 and len(co['new_modules'])==11
for p,h in co['sources'].items():assert sha(C/p)==h
for p,h in co['baseline_source_sha256'].items():assert sha(R/p)==h
paths=[Path(__file__),T/'prepare_candidate.py',T/'canonical-source-cohort.json',T/'parent-copy-origins.json',T/'LEAN_PATH',F/'manifest.json',F/'imported-modules.json']
paths += [C/p for p in co['sources']]+[R/p for p in co['baseline_source_sha256']]
paths += [p for p in C.rglob('*.olean*') if p.name!='Concise.olean']
search=[Path(p) for p in (T/'LEAN_PATH').read_text().strip().split(':')];resolved={}
for m in read(F/'imported-modules.json'):
 if m=='Concise':continue
 rel=Path(*m.split('.')).with_suffix('.olean');p=next((d/rel for d in search if (d/rel).is_file()),None);assert p is not None,m
 resolved[m]={'path':str(p),'sha256':sha(p)};paths.append(p)
 for suffix in ['.private','.server']:
  q=Path(str(p)+suffix)
  if q.exists():paths.append(q)
(D/'resolved-parent-import-artifacts.json').write_text(json.dumps(resolved,indent=2)+'\n');paths.append(D/'resolved-parent-import-artifacts.json')
pins={str(p):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'before_umbrella_artifact_sha256':sha(C/'Concise.olean'),'scope':'Strict private166 compilation from frozen private canonical155; no completed-main155 baseline claim. Only11 new artifacts and private umbrella may be written.'},indent=2)+'\n')
results=[]
for module in co['new_modules']+['Concise']:
 source=C/Path(*module.split('.')).with_suffix('.lean');artifact=source.with_suffix('.olean');cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(C),'-o',str(artifact),str(source)]
 start=time.monotonic()
 with (D/(module+'.log')).open('w') as log:proc=subprocess.run(cmd,cwd=C,env=dict(os.environ,LEAN_PATH=(T/'LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
 row={'module':module,'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'source_sha256':sha(source)}
 if proc.returncode==0:row['artifact_sha256']=sha(artifact)
 results.append(row);(D/'progress.json').write_text(json.dumps(results,indent=2)+'\n');print(json.dumps(row),flush=True)
 if proc.returncode!=0:print((D/(module+'.log')).read_text()[-5000:],flush=True);break
unchanged=all(sha(Path(p))==h for p,h in pins.items());passed=len(results)==12 and all(r['exit_code']==0 for r in results) and unchanged
result={'status':'passed-private-canonical166-strict-build' if passed else 'failed','all166sources_and_current155sources_unchanged':unchanged,'bound_parent_artifacts_unchanged':unchanged,'inputs_sha256':sha(D/'inputs.json'),'results':results,'main_files_written':False,'original_files_written':False,'baseline_scope':co['baseline_scope']};(D/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k!='results'}),flush=True);sys.exit(0 if passed else 1)
