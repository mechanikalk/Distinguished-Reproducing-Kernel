from pathlib import Path
import hashlib,json,subprocess,os,time
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[D/'Audit.lean',D/'run_audit.py',N/'LEAN_PATH']
for area,stems in {'unique':['NativeUniquePairCore','NativeUniquePairSemantics'],'ideal':['NativeIdealCore','NativeIdealSemantics'],'codecs':['NativeUniquePairCodecs'],'companion':['NativeCompanionCore','NativeCompanionMeaning','NativeUniquePairInterpretation','NativeUniquePairMembership','NativeCompanionMembership']}.items():
 for stem in stems:
  paths += [N/area/(stem+'.lean'),N/area/(stem+'.olean')]
C=R/'verification/work-native-geometry/canonical-candidate'
paths += sorted(p for p in C.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
paths += [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]
pins={str(p.relative_to(R)):sha(p) for p in paths};assert len(list((R/'Concise').rglob('*.lean')))==129
(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Private five root companion modules; no main/cache writes. Complete frozen130 sources/artifacts and currentmain130 sources bound before/after.'},indent=2)+'\n')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')];start=time.monotonic()
with (D/'Audit.log').open('w') as log:proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=(N/'LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
for p,h in pins.items():assert sha(R/p)==h,p
result={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':command,'inputs_sha256':sha(D/'inputs.json'),'bound_source_artifact_files_unchanged':True,'main130_sources_unchanged':True}
(D/'Audit-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True);print((D/'Audit.log').read_text()[-5000:],flush=True);raise SystemExit(proc.returncode)
