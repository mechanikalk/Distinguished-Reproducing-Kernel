from pathlib import Path
import os,json,hashlib,subprocess,sys,time
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
label=sys.argv[1];assert label in ['restricted-build','tests','audit']
assert not (D/(label+'-result.json')).exists()
source={'restricted-build':'NativeUniquePairCodecs.lean','tests':'Tests.lean','audit':'Audit.lean'}[label]
files=[D/source,D/'NativeUniquePairCodecs.lean',D/'validate.py',D/'prepare_validation.py',D/'import-origins.json']+list((D/'imports').rglob('*.lean'))+list((D/'imports').rglob('*.olean'))
if label!='restricted-build':files.append(D/'NativeUniquePairCodecs.olean')
if label=='audit':files.extend([D/'audit-head.txt',D/'audit-tail.txt'])
inputs={str(p.relative_to(R)):sha(p) for p in files}
main={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean']+sorted((R/'Concise').glob('*.lean'))}
assert len(main)==130
ip=D/(label+'-inputs.json');ip.write_text(json.dumps({'files':inputs,'main_source_sha256':main},indent=2)+'\n')
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D)]
if label=='restricted-build':cmd+=['-o',str(D/'NativeUniquePairCodecs.olean')]
cmd.append(str(D/source));env=dict(os.environ,LEAN_PATH=str(D)+os.pathsep+str(D/'imports'),LEAN_NUM_THREADS='1');start=time.monotonic()
with (D/(label+'.log')).open('w') as log:r=subprocess.run(cmd,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(R/p)==h for p,h in inputs.items());mainunchanged=all(sha(R/p)==h for p,h in main.items())
result={'exit_code':r.returncode,'seconds':time.monotonic()-start,'command':cmd,'lean_path':env['LEAN_PATH'],'inputs_sha256':sha(ip),'all_bound_files_unchanged':unchanged,'all_130_main_sources_unchanged':mainunchanged}
if label=='restricted-build' and r.returncode==0:result['artifact_sha256']=sha(D/'NativeUniquePairCodecs.olean')
(D/(label+'-result.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);print((D/(label+'.log')).read_text(),flush=True)
assert unchanged and mainunchanged
sys.exit(r.returncode)
