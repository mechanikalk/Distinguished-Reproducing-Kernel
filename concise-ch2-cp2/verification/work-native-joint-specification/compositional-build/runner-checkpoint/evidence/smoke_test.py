from pathlib import Path
import hashlib,json,shutil,subprocess,sys

D=Path(__file__).resolve().parent;S=D/'smoke';S.mkdir(exist_ok=False);G=S/'generated';G.mkdir();E=S/'evidence';E.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
for n in ['NativeJointStructuralComposition','NativeJointStructuralCompositionDemo']:
 shutil.copy2(D.parent/'compositional-checker'/(n+'.lean'),G/(n+'.lean'))
bad=G/'NativeCompositionalRunnerFailure.lean'
bad.write_text('import NativeJointStructuralCompositionDemo\nnamespace RunnerSmoke\ntheorem marker : False := by exact True.intro\nend RunnerSmoke\n')
mods=[('core','NativeJointStructuralComposition',[],'chunk'),('demo','NativeJointStructuralCompositionDemo',['NativeJointStructuralComposition'],'demo'),('failure','NativeCompositionalRunnerFailure',['NativeJointStructuralCompositionDemo'],'demo')]
plan={'schema_version':1,'generated_root':str(G),'modules':[{'id':i,'module':n,'source':n+'.lean','source_sha256':sha(G/(n+'.lean')),'dependencies':deps,'kind':kind} for i,n,deps,kind in mods]}
P=S/'plan.json';P.write_text(json.dumps(plan,indent=2)+'\n')
LP=S/'LEAN_PATH';LP.write_text(str(D.parent/'structural-checker/audit/imports')+'\n')
base=[sys.executable,str(D/'runner.py'),'build','--plan',str(P),'--run-id','smoke_v1','--lean-path-file',str(LP)]
records=[]
def run(label,args,expected):
 p=subprocess.run(args,capture_output=True,text=True);(E/(label+'.stdout')).write_text(p.stdout);(E/(label+'.stderr')).write_text(p.stderr)
 rec={'label':label,'command':args,'exit_code':p.returncode,'expected_exit_code':expected,'stdout_sha256':sha(E/(label+'.stdout')),'stderr_sha256':sha(E/(label+'.stderr'))};(E/(label+'.json')).write_text(json.dumps(rec,indent=2)+'\n');records.append(rec)
 assert p.returncode==expected,(label,p.stdout,p.stderr)
 print(json.dumps({'step':label,'exit_code':p.returncode}),flush=True)
 return p
run('01_inspect',[sys.executable,str(D/'runner.py'),'inspect','--plan',str(P)],0)
run('02_compile_prefix',base+['--stop-after','2'],0)
run('03_reuse_prefix',base+['--resume','--stop-after','2'],0)
R=D/'runs/smoke_v1';inv=read(R/'invocations/0002/result.json');assert inv['compiled_stages']==0 and inv['reused_stages']==2
run('04_preserve_lean_failure',base+['--resume'],1)
failed=R/'attempts/failure/0001';assert read(failed/'result.json')['status']=='failed';failed_hashes={str(p.relative_to(failed)):sha(p) for p in failed.rglob('*') if p.is_file()}
run('05_no_implicit_failed_retry',base+['--resume'],1)
assert not (R/'attempts/failure/0002').exists()
bad.write_text('import NativeJointStructuralCompositionDemo\nnamespace RunnerSmoke\ntheorem marker : True := True.intro\nend RunnerSmoke\n');plan['modules'][2]['source_sha256']=sha(bad);P.write_text(json.dumps(plan,indent=2)+'\n')
run('06_explicit_corrected_retry',base+['--resume','--retry-failed'],0)
assert read(R/'attempts/failure/0002/result.json')['status']=='passed'
for p,h in failed_hashes.items():assert sha(failed/p)==h
state=read(R/'state.json');success=read(state['NativeCompositionalRunnerFailure']['result']);published=Path(next(iter(success['published_artifacts'])));saved=published.read_bytes();published.chmod(0o644);published.write_bytes(saved+b'CORRUPTED')
try:run('07_reject_stale_artifact',base+['--resume'],1)
finally:published.write_bytes(saved);published.chmod(0o444)
demo=G/'NativeJointStructuralCompositionDemo.lean';saved_source=demo.read_bytes();demo.write_bytes(saved_source+b'\n')
try:run('08_reject_source_hash_drift',base+['--resume'],1)
finally:demo.write_bytes(saved_source)
run('09_exact_final_reuse',base+['--resume'],0)
last=sorted((R/'invocations').iterdir())[-1];assert read(last/'result.json')['compiled_stages']==0 and read(last/'result.json')['reused_stages']==3
summary={'status':'passed-bounded-runner-smoke','whole_datum_compiled':False,'original_or_generated_emitter_sources_written':False,'runner_sha256':sha(D/'runner.py'),'cases':records,'failed_attempt_preserved':failed_hashes,'checks':['strict compile of copied existing generic/demo modules','exact successful prefix reuse with zero recompilation','deliberate Lean error retained','failed retry requires explicit flag','corrected failed source retried while successful prefix reused','stale published olean rejected','changed generated source hash rejected','restored exact state reuses all three successful stages']}
(S/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({'status':summary['status'],'summary_sha256':sha(S/'summary.json')},indent=2))
