from pathlib import Path
import hashlib,json,os,subprocess,time
D=Path(__file__).resolve().parent;Q=D.parent;R=Q.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[D/'Audit.lean',D/'run_audit.py',Q/'LEAN_PATH']
modules={
'core':['NativeGeometryCore','NativeQuadranceCore'],
'codecs':['NativeGeometryCodecs'],
'semantics':['NativeGeometryMeaning','NativeGeometrySemantics','NativeQuadranceMeaning'],
'membership':['NativeGeometryPacket','NativeGeometryInterpretation','NativeGeometryMembership','NativeQuadranceMembership','NativeGeometryCarried']}
for area,stems in modules.items():
 for stem in stems:paths += [Q/area/(stem+'.lean'),Q/area/(stem+'.olean')]
paths += [Q/'membership/final-build-summary.json']
paths += sorted((Q/'membership/final-build').glob('*result.json'))
C=R/'verification/work-kernel-pairing/canonical-candidate'
paths += sorted(p for p in C.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.olean' in p.name))
paths += [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]
pins={str(p.relative_to(R)):sha(p) for p in paths}
assert len(list((R/'Concise').rglob('*.lean')))==118
(D/'inputs.json').write_text(json.dumps({'files':pins,'scope':'Private root membership5 actual owners, all frozen native dependencies and canonical119 artifacts; main119 source pins before/after.'},indent=2)+'\n')
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(D/'Audit.lean')]
start=time.monotonic()
with (D/'Audit.log').open('w') as log:proc=subprocess.run(command,cwd=D,env=dict(os.environ,LEAN_PATH=(Q/'LEAN_PATH').read_text().strip(),LEAN_NUM_THREADS='1'),stdout=log,stderr=subprocess.STDOUT)
for p,h in pins.items():assert sha(R/p)==h,p
result={'exit_code':proc.returncode,'seconds':time.monotonic()-start,'command':command,'inputs_sha256':sha(D/'inputs.json'),'bound_source_artifact_files_unchanged':True,'main119_sources_unchanged':True}
(D/'Audit-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True);print((D/'Audit.log').read_text()[-5000:],flush=True)
raise SystemExit(proc.returncode)
