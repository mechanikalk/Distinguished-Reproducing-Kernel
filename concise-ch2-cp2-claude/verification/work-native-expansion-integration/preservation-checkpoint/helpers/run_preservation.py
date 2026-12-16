from pathlib import Path
import hashlib,json,os,subprocess,time,sys
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'canonical-preservation';P=R/'verification/work-native-finite-expansions/checkpoint';F=R/'verification/native-kernel-return-canonical-checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
paths=[Path(__file__),T/'prepare_preservation.py',D/'support.txt',D/'old-frozen155-Compare.lean',D/'prototype-Compare.lean',*D.glob('*_LEAN_PATH'),F/'manifest.json',P/'manifest.json',T/'canonical-source-cohort.json',T/'build/result.json']
for directory in [P/'candidate',P/'auxiliary',F/'candidate',T/'candidate']:
 paths+=sorted(p for p in directory.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
audit=read(T/'canonical-audit/inputs.json');paths+=[Path(p) for p in audit['files']];paths.append(T/'canonical-audit/inputs.json')
pins={str(p):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Frozen private canonical1555926 raw comparison and frozen Z10+externalW1 prototype193 private-module-prefix-only comparison against166. Current main155 completed proof artifacts are not this old baseline.'},indent=2)+'\n')
results=[]
for label in ['old-frozen155','prototype']:
 cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/(label+'-Compare.lean'))]
 start=time.monotonic()
 with (D/(label+'.log')).open('w') as log:proc=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=(D/'NEW_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
 unchanged=all(sha(Path(p))==h for p,h in pins.items());out={'label':label,'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'inputs.json'),'bound_inputs_unchanged':unchanged}
 target=D/(label+'-comparison.json')
 if target.exists():out['comparison_sha256']=sha(target)
 (D/(label+'-result.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/(label+'.log')).read_text()[-3000:],flush=True);results.append(out)
 if proc.returncode!=0 or not unchanged:sys.exit(1)
(D/'result.json').write_text(json.dumps({'status':'passed','results':results,'inputs_sha256':sha(D/'inputs.json')},indent=2)+'\n')
