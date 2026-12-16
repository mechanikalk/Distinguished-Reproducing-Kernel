from pathlib import Path
import hashlib,json,os,subprocess,time,sys
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'actual-main155-preservation';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
paths=[Path(__file__),T/'prepare_actual_main.py',D/'old-main-Compare.lean',D/'MAIN_LEAN_PATH',D/'NEW_LEAN_PATH',D/'snapshot.json',D/'main-audit.json',D/'main-local-references-raw.json']
paths += sorted(p for p in (D/'frozen-main155').rglob('*') if p.is_file())
audit=read(T/'canonical-audit/inputs.json');paths += [Path(p) for p in audit['files']]
pins={str(p):sha(p) for p in paths};(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Actual built main1555926 raw statements/proofs/universes/kinds/metadata/owners compared to candidate166; separate from prior frozen155 comparison.'},indent=2)+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'old-main-Compare.lean')];start=time.monotonic()
with (D/'old-main.log').open('w') as log:p=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=(D/'NEW_LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items());out={'label':'actual-main155','exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'inputs.json'),'bound_inputs_unchanged':unchanged,'comparison_sha256':sha(D/'old-main-comparison.json') if (D/'old-main-comparison.json').exists() else None}
(D/'old-main-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/'old-main.log').read_text()[-2500:],flush=True);sys.exit(0 if p.returncode==0 and unchanged else 1)
