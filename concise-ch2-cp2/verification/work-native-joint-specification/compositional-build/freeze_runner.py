from pathlib import Path
import hashlib,json,shutil
D=Path(__file__).resolve().parent;P=D/'runner-checkpoint';assert not P.exists()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
s=read(D/'smoke_v2/summary.json');assert s['status']=='passed-bounded-runner-smoke' and s['runner_sha256']==sha(D/'runner.py') and len(s['cases'])==13
assert all(r['exit_code']==r['expected_exit_code'] for r in s['cases'])
state=read(D/'runs/smoke_v2/state.json')
for v in state.values():
 assert sha(v['result'])==v['result_sha256'];r=read(v['result']);assert r['status']=='passed'
 for p,h in r['published_artifacts'].items():assert sha(p)==h
for folder in [D/'runs/smoke_v1',D/'runs/smoke_v2']:
 for p in folder.glob('attempts/*/*/result.json'):
  r=read(p);assert sha(p.parent/'inputs.json')==r['inputs_sha256'];assert sha(p.parent/'output.log')==r['output_log_sha256'];i=read(p.parent/'inputs.json');assert sha(i['source_snapshot'])==r['source_sha256']
roots=[D/n for n in ['runner.py','make_validation_plan.py','runner-contract.json','smoke_test.py','smoke_resume.py','smoke_test_v2.py','freeze_runner.py','smoke','smoke_v2','runs/smoke_v1','runs/smoke_v2']]
files=[]
for p in roots:
 files.extend([p] if p.is_file() else [q for q in sorted(p.rglob('*')) if q.is_file()])
P.mkdir();origins={}
for p in files:
 q=P/'evidence'/p.relative_to(D);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);origins[str(q.relative_to(P))]={'path':str(p),'sha256':sha(p)}
summary={'status':'frozen-strict-incremental-runner-with-bounded-smoke','runner_sha256':sha(D/'runner.py'),'smoke_cases':13,'smoke_summary_sha256':sha(D/'smoke_v2/summary.json'),'validation_helper_sha256':sha(D/'make_validation_plan.py'),'contract_sha256':sha(D/'runner-contract.json'),'live_joint_run_excluded':True,'first_failed_lean_attempts_preserved':True,'first_harness_path_error_and_separate_continuation_preserved':True,'root_validation_prepared_only':True,'scope':'Build tooling and bounded three-module smoke; this archive does not establish whole-datum acceptance or axiomatic closure.'}
(P/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
hashes={str(p.relative_to(P)):sha(p) for p in sorted(P.rglob('*')) if p.is_file()}
(P/'manifest.json').write_text(json.dumps({'status':summary['status'],'files':hashes,'source_origins':origins,'original_written':False,'main_written':False,'live_joint_run_excluded':True},indent=2)+'\n')
for p in P.rglob('*'):
 if p.is_file():p.chmod(0o444)
print(json.dumps({'manifest':str(P/'manifest.json'),'sha256':sha(P/'manifest.json'),'files':len(hashes),'summary_sha256':sha(P/'summary.json')},indent=2))
