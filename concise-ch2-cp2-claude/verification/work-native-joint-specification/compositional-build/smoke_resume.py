"""Continue the preserved smoke after a harness-only Path/string error at step7."""
from pathlib import Path
import hashlib,json,subprocess,sys
D=Path(__file__).resolve().parent;S=D/'smoke';G=S/'generated';E=S/'evidence';P=S/'plan.json';LP=S/'LEAN_PATH';R=D/'runs/smoke_v1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
base=[sys.executable,str(D/'runner.py'),'build','--plan',str(P),'--run-id','smoke_v1','--lean-path-file',str(LP)]
records=[read(p) for p in sorted(E.glob('*.json'))];assert len(records)==6 and all(r['exit_code']==r['expected_exit_code'] for r in records)
failed=R/'attempts/failure/0001';failed_hashes={str(p.relative_to(failed)):sha(p) for p in failed.rglob('*') if p.is_file()}
def run(label,args,expected):
 p=subprocess.run(args,capture_output=True,text=True);(E/(label+'.stdout')).write_text(p.stdout);(E/(label+'.stderr')).write_text(p.stderr)
 rec={'label':label,'command':args,'exit_code':p.returncode,'expected_exit_code':expected,'stdout_sha256':sha(E/(label+'.stdout')),'stderr_sha256':sha(E/(label+'.stderr'))};(E/(label+'.json')).write_text(json.dumps(rec,indent=2)+'\n');records.append(rec)
 assert p.returncode==expected,(label,p.stdout,p.stderr)
 print(json.dumps({'step':label,'exit_code':p.returncode}),flush=True)
state=read(R/'state.json');success=read(state['NativeCompositionalRunnerFailure']['result']);published=Path(next(iter(success['published_artifacts'])));saved=published.read_bytes();published.chmod(0o644);published.write_bytes(saved+b'CORRUPTED')
try:run('07_reject_stale_artifact',base+['--resume'],1)
finally:published.write_bytes(saved);published.chmod(0o444)
demo=G/'NativeJointStructuralCompositionDemo.lean';saved_source=demo.read_bytes();demo.write_bytes(saved_source+b'\n')
try:run('08_reject_source_hash_drift',base+['--resume'],1)
finally:demo.write_bytes(saved_source)
run('09_exact_final_reuse',base+['--resume'],0)
last=sorted((R/'invocations').iterdir())[-1];assert read(last/'result.json')['compiled_stages']==0 and read(last/'result.json')['reused_stages']==3
for p,h in failed_hashes.items():assert sha(failed/p)==h
summary={'status':'passed-bounded-runner-smoke','whole_datum_compiled':False,'original_or_generated_emitter_sources_written':False,'runner_sha256':sha(D/'runner.py'),'cases':records,'failed_attempt_preserved':failed_hashes,'harness_continuation':'First harness stopped after successful step6 because its read helper received a string. Original harness retained unchanged; this separate continuation completed steps7-9 without rerunning accepted compilation.','checks':['strict compile of copied existing generic/demo modules','exact successful prefix reuse with zero recompilation','deliberate Lean error retained','failed retry requires explicit flag','corrected failed source retried while successful prefix reused','stale published olean rejected','changed generated source hash rejected','restored exact state reuses all three successful stages']}
(S/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({'status':summary['status'],'summary_sha256':sha(S/'summary.json')},indent=2))
