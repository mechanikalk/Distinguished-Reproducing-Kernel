from pathlib import Path
import hashlib,json,os,subprocess,time,sys
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'canonical-audit';C=T/'candidate';P=R/'verification/work-native-finite-expansions/checkpoint';F=R/'verification/native-kernel-return-canonical-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert read(T/'build/result.json')['status']=='passed-private-canonical166-strict-build'
co=read(T/'canonical-source-cohort.json');assert len(co['sources'])==166
for p,h in co['sources'].items():assert sha(C/p)==h,p
search=list(map(Path,(T/'LEAN_PATH').read_text().strip().split(':')));assert search[0]==C
lean_path=':'.join(map(str,[D,*search]));(D/'LEAN_PATH').write_text(lean_path+'\n')
syntax=(D/'Audit.lean').read_text().replace('run_cmd do','def validateAuditSyntax : CommandElabM Unit := do')
(D/'Syntax.lean').write_text(syntax)
paths=[D/'Audit.lean',D/'Syntax.lean',T/'prepare_audit.py',Path(__file__),D/'expected-inventory.json',D/'baseline-owned-inventory.json',D/'LEAN_PATH',T/'canonical-source-cohort.json',T/'build/result.json',T/'build/inputs.json',P/'manifest.json',P/'summary.json',F/'manifest.json']
paths+=sorted(p for p in C.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
paths += [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))];assert len(list((R/'Concise').rglob('*.lean')))==154
oldimports=read(F/'imported-modules.json');proto=read(P/'evidence/audit/imported-modules.json');paths += [F/'imported-modules.json',P/'evidence/audit/imported-modules.json']
stems={x.removeprefix('Concise.') for x in co['new_modules']};mods=set(oldimports)|{'Concise.'+x if x in stems else x for x in proto}|set(co['new_modules'])|{'Concise'}
resolved={}
for m in sorted(mods):
 rel=Path(*m.split('.')).with_suffix('.olean');p=next((d/rel for d in search if (d/rel).is_file()),None);assert p is not None,m
 resolved[m]={'path':str(p),'sha256':sha(p)};paths.append(p)
 for suffix in ['.private','.server']:
  q=Path(str(p)+suffix)
  if q.exists():paths.append(q)
(D/'resolved-import-artifacts.json').write_text(json.dumps(resolved,indent=2)+'\n');paths.append(D/'resolved-import-artifacts.json')
pins={str(p):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Fresh canonical166; actual new owners and explicitly classified old shared prototype names. Frozen canonical155 baseline. Exact actual imports and current155 proof sources bound; no completed-main claim.'},indent=2)+'\n')
for stem in ['Syntax','Audit']:
 cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/(stem+'.lean'))]
 start=time.monotonic()
 with (D/(stem+'.log')).open('w') as log:proc=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=lean_path,LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
 unchanged=all(sha(Path(p))==h for p,h in pins.items());out={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged,'main155_sources_unchanged':unchanged}
 if stem=='Audit' and proc.returncode==0:
  actual=set(read(D/'imported-modules.json'));assert actual<=mods,sorted(actual-mods);out['all_actual_imported_modules_bound']=True
  out['outputs']={p.name:sha(p) for p in D.glob('*.json') if p.name not in ['inputs.json','Audit-result.json']}
 (D/(stem+'-result.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/(stem+'.log')).read_text()[-3000:],flush=True)
 if proc.returncode!=0 or not unchanged:sys.exit(1)
