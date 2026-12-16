from pathlib import Path
import os,subprocess,json,hashlib,time
D=Path(__file__).resolve().parent;J=D.parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files=list(J.glob('NativeJoint*.lean'))+list(J.glob('NativeJoint*.olean'))+list((J/'codec-dependencies').rglob('*.lean'))+list((J/'codec-dependencies').rglob('*.olean'))+[D/'Audit.lean']
pins={str(p.relative_to(J)):sha(p) for p in files};lp=str(J)+':'+str(J/'codec-dependencies');cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true',str(D/'Audit.lean')]
inputs={'command':cmd,'LEAN_PATH':lp,'files':pins};(D/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n');start=time.time()
with (D/'output.log').open('w') as f:r=subprocess.run(cmd,cwd=J,env={**os.environ,'LEAN_PATH':lp},stdout=f,stderr=subprocess.STDOUT)
unchanged=all(sha(J/p)==h for p,h in pins.items());out={'status':'passed' if r.returncode==0 and unchanged else 'failed','returncode':r.returncode,'elapsed_seconds':time.time()-start,'inputs_sha256':sha(D/'inputs.json'),'all_source_artifact_pins_unchanged':unchanged};(D/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((D/'output.log').read_text())
