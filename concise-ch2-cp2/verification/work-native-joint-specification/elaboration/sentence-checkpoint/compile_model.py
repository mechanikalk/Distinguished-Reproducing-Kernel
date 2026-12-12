from pathlib import Path
import hashlib,json,os,subprocess,time,sys
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];F=R/'verification/native-kernel-return-canonical-checkpoint/candidate';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();stem,attempt=sys.argv[1:];B=D/(stem+'-build-'+attempt);assert not B.exists();B.mkdir()
external=[p for p in (J/'model/LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')];lp=':'.join(map(str,[D,J,J/'model',J/'rows',F,*external]));(B/'LEAN_PATH').write_text(lp+'\n')
paths=[Path(__file__),D/(stem+'.lean'),B/'LEAN_PATH',D/'generic-source-cohort.json']
for base in [D,J/'model',J/'rows',F]:
 paths.extend(p for p in base.rglob('*') if p.is_file() and p.suffix in ['.lean','.olean'] and (base==F or p.parent==base) and p!=D/(stem+'.olean'))
for n in ['NativeJointSyntax','NativeJointSentence']:paths += [J/(n+'.lean'),J/(n+'.olean')]
pins={str(p):sha(p) for p in paths};(B/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Private literal joint AST interpretation; fixed generic layer and source relation model, frozen155 Concise dependencies.'},indent=2)+'\n');(B/'source.lean').write_bytes((D/(stem+'.lean')).read_bytes())
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),'-o',str(D/(stem+'.olean')),str(D/(stem+'.lean'))];start=time.monotonic()
with (B/'build.log').open('w') as log:p=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=lp,LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
r={'exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(B/'inputs.json'),'bound_inputs_unchanged':all(sha(Path(p))==h for p,h in pins.items())}
if p.returncode==0:r['artifact_sha256']=sha(D/(stem+'.olean'))
(B/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r));print((B/'build.log').read_text()[-10000:]);sys.exit(0 if p.returncode==0 and r['bound_inputs_unchanged'] else 1)
