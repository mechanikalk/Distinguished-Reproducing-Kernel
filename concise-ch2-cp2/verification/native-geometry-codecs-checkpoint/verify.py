from pathlib import Path
import os,hashlib,json,subprocess,time
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
bound=[D/'NativeGeometryCodecs.lean',D/'CodecTests.lean',D/'verify.py',D.parent/'core/NativeGeometryCore.lean',D.parent/'core/NativeGeometryCore.olean']
inputs={str(p.relative_to(D.parent)):sha(p) for p in bound}
(D/'verification-inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
lean='/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean'
env=dict(os.environ,LEAN_PATH=str(D)+os.pathsep+str(D.parent/'core'),LEAN_NUM_THREADS='1')
commands=[('strict-compile',[lean,'-DwarningAsError=true','-R',str(D),'-o',str(D/'NativeGeometryCodecs.olean'),str(D/'NativeGeometryCodecs.lean')]),('raw-code-tests',[lean,'-DwarningAsError=true','-R',str(D),str(D/'CodecTests.lean')])]
results=[]
for label,command in commands:
 start=time.monotonic()
 with (D/(label+'.log')).open('w') as log: proc=subprocess.run(command,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT)
 result={'label':label,'command':command,'exit_code':proc.returncode,'seconds':time.monotonic()-start,'inputs_sha256':sha(D/'verification-inputs.json'),'bound_inputs_unchanged':all(sha(D.parent/p)==h for p,h in inputs.items())}
 (D/(label+'-result.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
 assert result['exit_code']==0 and result['bound_inputs_unchanged'],label
 results.append(result)
assert sha(D.parent/'core/NativeGeometryCore.lean')=='30d72a17a3d3fc6f2201c926d5e132f89953d9ddafa392bc1e9752f0e10bf819'
assert sha(D.parent/'core/NativeGeometryCore.olean')=='c37f27f76227ed62625a56a1c383f18e5f0a1885c76d71b23b50f0959f3542e2'
(D/'verification-result.json').write_text(json.dumps({'status':'passed','results':results,'source_sha256':sha(D/'NativeGeometryCodecs.lean'),'artifact_sha256':sha(D/'NativeGeometryCodecs.olean'),'raw_tests':14,'source_imports':['NativeGeometryCore'],'imports_context':'Only private core/codecs roots plus Lean installation; no Mathlib/Lake search path.'},indent=2)+'\n')
