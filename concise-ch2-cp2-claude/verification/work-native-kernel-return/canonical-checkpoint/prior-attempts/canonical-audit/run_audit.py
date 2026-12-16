from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];C=Y/'canonical-candidate';P=Y/'checkpoint';F=R/'verification/native-datum-clauses-canonical-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert read(Y/'canonical-build/result.json')['status']=='passed-private-canonical155-strict-build'
co=read(Y/'canonical-source-cohort.json');assert len(co['sources'])==155
for p,h in co['sources'].items():assert sha(C/p)==h,p
external=[p for p in (Y/'CANONICAL_LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')]
search=[C,*map(Path,external)];lean_path=':'.join(map(str,[D,*search]));(D/'LEAN_PATH').write_text(lean_path+'\n')
paths=[D/'Audit.lean',D/'prepare_audit.py',Path(__file__),D/'expected-inventory.json',D/'LEAN_PATH',Y/'canonical-source-cohort.json',Y/'canonical-build/result.json',Y/'canonical-build/inputs.json',P/'manifest.json',P/'summary.json']
paths+=sorted(p for p in C.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
paths += [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]
assert len(list((R/'Concise').rglob('*.lean')))==139
oldimports=read(F/'evidence/imported-modules.json') if (F/'evidence/imported-modules.json').exists() else read(R/'verification/work-native-datum-clauses/canonical-audit/imported-modules.json')
proto=read(P/'evidence/audit/imported-modules.json');stems={x.removeprefix('Concise.') for x in co['new_modules']}
mods=set(oldimports)|{'Concise.'+x if x in stems else x for x in proto}|set(co['new_modules'])|{'Concise'}
resolved={}
for m in sorted(mods):
 rel=Path(*m.split('.')).with_suffix('.olean');p=next((d/rel for d in search if (d/rel).is_file()),None)
 assert p is not None,m
 resolved[m]={'path':str(p),'sha256':sha(p)};paths.append(p)
 for suffix in ['.private','.server']:
  q=Path(str(p)+suffix)
  if q.exists():paths.append(q)
(D/'resolved-import-artifacts.json').write_text(json.dumps(resolved,indent=2)+'\n');paths.append(D/'resolved-import-artifacts.json')
# Absolute keys permit exact toolchain and package artifact binding without misclassifying external files.
pins={str(p):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Fresh canonical155 census and every409 new-owned builtin/memo AX; actual resolved imported artifacts and main140 sources bound.'},indent=2)+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
start=time.monotonic()
with (D/'Audit.log').open('w') as log:proc=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=lean_path,LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items())
out={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged,'main140_sources_unchanged':unchanged}
if proc.returncode==0:
 actual=set(read(D/'imported-modules.json'));assert actual<=mods,sorted(actual-mods)
 out['all_actual_imported_modules_bound']=True
 out['outputs']={p.name:sha(p) for p in D.glob('*.json') if p.name not in ['inputs.json','Audit-result.json']}
(D/'Audit-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/'Audit.log').read_text()[-5000:],flush=True);sys.exit(0 if proc.returncode==0 and unchanged else 1)
