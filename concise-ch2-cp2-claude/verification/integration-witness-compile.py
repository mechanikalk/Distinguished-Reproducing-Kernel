from pathlib import Path
import shutil,json,os,subprocess,time,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path('/private/tmp/CH2WitnessIntegration');(D/'Concise').mkdir(parents=True,exist_ok=True)
cache=R/'.lake/build/lib/lean/Concise'
for p in cache.rglob('*'):
 if p.is_file():
  q=D/'Concise'/p.relative_to(cache);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
for p in Path('/private/tmp/CH2EncoderIntegration/Concise').glob('ConstructiveTraceEncoder.*'):
 if p.is_file():shutil.copy2(p,D/'Concise'/p.name)
base=Path('/private/tmp/CH2MembershipIntegration/LEAN_PATH').read_text().strip().split(':');env=os.environ.copy();env['LEAN_PATH']=':'.join([str(D),*base[1:]]);(D/'LEAN_PATH').write_text(env['LEAN_PATH']+'\n');rows=[]
for n in ['ConstructiveWitness','SolutionMembership','MemberGeometry','CubicCertificate','CubicSolution','CubicCheckerBridge','ProductSolution','CarriedCertificate','CompatibleCertificate']:
 p=R/'Concise'/(n+'.lean');cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(R),'-o',str(D/'Concise'/(n+'.olean')),str(p)];t=time.monotonic();q=subprocess.run(cmd,cwd=R,env=env,text=True,capture_output=True);(D/(n+'.log')).write_text(q.stdout+q.stderr);row={'module':n,'command':cmd,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'exit_code':q.returncode,'seconds':time.monotonic()-t};rows.append(row);(D/'compile-results.json').write_text(json.dumps(rows,indent=2)+'\n');print(json.dumps(row),flush=True)
 if q.returncode:print(q.stdout+q.stderr,flush=True);raise SystemExit(q.returncode)
