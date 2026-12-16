from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];P=Y/'checkpoint';F=R/'verification/native-datum-clauses-canonical-checkpoint/candidate'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
paths=[Path(__file__),D/'prepare.py',D/'support.txt',D/'old-main-Compare.lean',D/'prototype-Compare.lean',*D.glob('*_LEAN_PATH'),D/'frozen-main140-manifest.json',P/'manifest.json',Y/'canonical-source-cohort.json',Y/'canonical-build/result.json']
for directory in [P/'candidate',F,Y/'canonical-candidate',D/'frozen-main140']:
 paths+=sorted(p for p in directory.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
# Reuse exact external artifact bindings from the concurrent fresh collector, adding old prototype/main artifact trees above.
audit=read(Y/'canonical-audit/inputs.json');paths += [Path(p) for p in audit['files']]
paths += [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]
pins={str(p):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Separate exact actual-main140 5519 raw comparison and frozen combined prototype409 private-prefix-only comparison against canonical155.'},indent=2)+'\n')
results=[]
for label in ['old-main','prototype']:
 cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/(label+'-Compare.lean'))]
 start=time.monotonic()
 with (D/(label+'.log')).open('w') as log:proc=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=(D/'NEW_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
 unchanged=all(sha(Path(p))==h for p,h in pins.items())
 out={'label':label,'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'inputs.json'),'bound_inputs_unchanged':unchanged}
 target=D/(label+'-comparison.json')
 if target.exists():out['comparison_sha256']=sha(target)
 (D/(label+'-result.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/(label+'.log')).read_text()[-3000:],flush=True);results.append(out)
 if proc.returncode!=0 or not unchanged:sys.exit(1)
(D/'result.json').write_text(json.dumps({'status':'passed','results':results,'inputs_sha256':sha(D/'inputs.json')},indent=2)+'\n')
