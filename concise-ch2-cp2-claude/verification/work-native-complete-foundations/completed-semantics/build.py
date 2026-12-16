from pathlib import Path
import hashlib,json,os,subprocess,sys,time
D=Path(__file__).resolve().parent;R=D.parents[2];L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
module=sys.argv[1];attempt=sys.argv[2];source=D/(module+'.lean');out=D/'builds'/attempt;out.mkdir(parents=True)
inputs={str(source):sha(source),str(L/'bin/lean'):sha(L/'bin/lean'),str(Path(__file__).resolve()):sha(__file__)}
snapshot=out/source.name;snapshot.write_bytes(source.read_bytes())
env={k:v for k,v in os.environ.items() if k not in {'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'}}
env['LEAN_PATH']=':'.join(map(str,[D,R/'verification/work-native-section-completion/cauchy-scalars',R/'verification/work-native-section-completion/cauchy-inverse',R/'verification/work-native-section-completion/cauchy-positive',R/'verification/work-native-section-completion/completed-geometry',R/'verification/work-native-positive-foundations/positive-rules',R/'verification/work-native-positive-foundations/inverse-certificates',R/'verification/work-native-positive-foundations/noncompact-sections',R/'verification/work-native-positive-foundations/hyperbolic-series',R/'verification/work-datum-foundations/field-semantics',R/'verification/work-datum-foundations/field-inverse-semantics',R/'verification/work-datum-foundations/scalar-field',R/'verification/work-datum-foundations/point-geometry',R/'verification/work-native-foundations/scalar-semantics',R/'verification/work-native-joint-specification/conditional-halving',R/'verification/work-native-joint-specification/halving-certificate',R/'verification/work-native-joint-specification/operator-certificate',R/'verification/work-native-joint-specification/quarter-turn-certificate',R/'.lake/build/lib/lean',L/'lib/lean']))
command=[str(L/'bin/lean'),'-DwarningAsError=true','-o',str(out/(module+'.olean')),str(source)]
probe=subprocess.run([str(L/'bin/lean'),'--deps',str(source)],cwd=D,env=env,capture_output=True,text=True)
(out/'deps.stdout').write_text(probe.stdout);(out/'deps.stderr').write_text(probe.stderr);assert probe.returncode==0
for line in probe.stdout.splitlines():
 p=Path(line.strip());assert p.is_file();inputs[str(p)]=sha(p)
 for ext in ['.olean.private','.olean.server','.ilean','.ir']:
  q=p.with_suffix(ext)
  if q.is_file():inputs[str(q)]=sha(q)
record={'files':inputs,'command':command,'cwd':str(D),'LEAN_PATH':env['LEAN_PATH'],'source_snapshot':str(snapshot),'scope':'Strict local -o compilation with source snapshot and direct imported artifacts pinned; no full forest audit claimed.'}
(out/'inputs.json').write_text(json.dumps(record,indent=2)+'\n');start=time.monotonic()
with (out/'output.log').open('w') as log:r=subprocess.run(command,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT)
result={'status':'passed' if r.returncode==0 else 'failed','exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(source),'inputs_sha256':sha(out/'inputs.json'),'output_log_sha256':sha(out/'output.log'),'all_inputs_unchanged':all(sha(p)==h for p,h in inputs.items())}
if r.returncode==0:
 artifact=out/(module+'.olean');result['artifact_sha256']=sha(artifact);(D/(module+'.olean')).write_bytes(artifact.read_bytes())
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));print((out/'output.log').read_text())
sys.exit(r.returncode)
