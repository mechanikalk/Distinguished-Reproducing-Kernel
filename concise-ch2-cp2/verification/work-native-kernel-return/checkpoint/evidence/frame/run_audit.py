from pathlib import Path
import os,json,hashlib,subprocess,sys,time
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];C=R/'verification/work-native-datum-clauses/canonical-candidate'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
attempt=sys.argv[1];assert attempt.isdigit();O=D/('audit-'+attempt);O.mkdir()
source=D/'Audit.lean'
files=[source,Path(__file__),Y/'LEAN_PATH',Y/'lookup-rebuild/result.json',D/'NativeFrameKernelMeaning.lean',D/'NativeFrameKernelMeaning.olean',D/'build-2/result.json']
for stem in ['NativeFrameKernelCore','NativeEqualityProblemSemantics','NativeEqualityProblemCore','NativeEqualityCore','NativeEqualitySemantics','NativeKernelReturnCore']:
 files += [Y/(stem+s) for s in ['.lean','.olean']]
cohort=read(R/'verification/work-native-datum-clauses/canonical-source-cohort.json')
for rel,h in cohort['sources'].items():
 assert sha(C/rel)==h
 files += [C/rel,(C/rel).with_suffix('.olean')]
pins={str(p.relative_to(R)):sha(p) for p in files};(O/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');(O/'source.lean').write_bytes(source.read_bytes())
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(D),str(source)]
started=time.monotonic()
with (O/'compile.log').open('w') as log:
 p=subprocess.run(cmd,cwd=D,env=dict(os.environ,LEAN_PATH=str(D)+':'+(Y/'LEAN_PATH').read_text().strip()),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(R/rel)==h for rel,h in pins.items())
out={'exit_code':p.returncode,'seconds':time.monotonic()-started,'command':cmd,'inputs_sha256':sha(O/'inputs.json'),'bound_sources_artifacts_unchanged':unchanged,'source_sha256':sha(source)}
if p.returncode==0:out['owned_axioms_sha256']=sha(D/'owned-axioms.json');out['full_graph_sha256']=sha(D/'full-graph.json')
(O/'result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out));print((O/'compile.log').read_text()[-15000:]);sys.exit(0 if p.returncode==0 and unchanged else 1)
