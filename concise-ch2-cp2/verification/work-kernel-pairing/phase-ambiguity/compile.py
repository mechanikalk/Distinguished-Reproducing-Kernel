from pathlib import Path
import os,subprocess,time,hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-kernel-pairing';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();source=D/'PhaseAmbiguity.lean'
assert sha(Q/'phase-recovery/PhaseRecovery.lean')=='7559a6485e5722dc943c48cdb16f06f45520089f1c3a4b3e398a5cfb20117bfd'
assert sha(Q/'phase-recovery/PhaseRecovery.olean')=='0c19ca93f3b079ff460f0ce813dc14ce3e9101abfc8f67d652f70affe54d9025'
assert sha(Q/'noncompact/NoncompactPairing.lean')=='fd20781d395bdb7f775161798e5b1422798b1669f93ff97a22355710b6ea22bc'
assert sha(Q/'noncompact/NoncompactPairing.olean')=='e5db8e21898c1639316d03d234eaaaa3409578a7b6732d5e4c7e66f9c2b2c85b'
assert sha(R/'verification/concise-audit.json')=='3dc75d4478927736c304b06b256caf1ff4a537375ac85b776a5aeead648cf30b'
i=1
while (D/f'compile-{i}-result.json').exists():i+=1
initial=sha(source);(D/f'PhaseAmbiguity-attempt-{i}.lean').write_bytes(source.read_bytes())
env=dict(os.environ);env['LEAN_PATH']=':'.join([str(D),str(Q/'phase-recovery'),str(Q/'noncompact'),str(R/'verification/next-kernel-pairing-recovery-checkpoint'),(R/'verification/work-construction-validity/BASELINE_LEAN_PATH').read_text().strip()]);env['LEAN_NUM_THREADS']='4'
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-o',str(D/'PhaseAmbiguity.olean'),str(source)]
t=time.monotonic()
with (D/f'compile-{i}.log').open('w') as log:result=subprocess.run(command,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT)
record={'exit_code':result.returncode,'seconds':time.monotonic()-t,'source_sha256':initial,'source_unchanged':sha(source)==initial,'command':command,'lean_path':env['LEAN_PATH']}
if result.returncode==0:record['artifact_sha256']=sha(D/'PhaseAmbiguity.olean')
(D/f'compile-{i}-result.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2));print((D/f'compile-{i}.log').read_text())
