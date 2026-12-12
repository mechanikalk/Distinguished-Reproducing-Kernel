"""Pin the applied140 lineage for peer review; no main metadata writes."""
from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');N=R/'verification/work-native-datum-clauses';D=N/'mapping';W=D/'workflow';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());pin=lambda p:{'path':str(p.relative_to(R)),'sha256':sha(p)}
c=read(W/'workflow-contract-canonical-fixed.json');ar=read(N/'application-review.json');app=read(N/'application-result.json')
assert ar['status']=='passed' and ar['unresolved']==[] and app['status']=='applied-awaiting-fresh-main-audit'
assert ar['application_inputs_sha256']==app['application_inputs_sha256']==sha(N/'application-inputs.json')
assert ar['application_script_sha256']==app['application_script_sha256']==sha(N/'apply_candidate.py') and ar['changes']==app['changes'] and len(app['changes'])==25
cohort=read(N/'canonical-source-cohort.json');assert app['source_sha256']==cohort['sources'] and len(cohort['sources'])==140
assert all(sha(R/rel)==h for rel,h in app['source_sha256'].items())
checker=R/'verification/native-datum-clauses-checker-checkpoint/manifest.json';assert sha(checker)=='05777e68eb740a8056b2d138c4ef8a07c51fda7e8ff3a9f8e019ddeb4f823991'
c['package_manifests'].append(pin(checker));c['checker_contract']=pin(checker.parent/'native-datum-final-contract.json');c['ready_top']=pin(D/'integration-native-datum-clauses-ready.json')
c['application_inputs_sha256']=sha(N/'application-inputs.json');c['application_review_sha256']=sha(N/'application-review.json');c['application_result']=pin(N/'application-result.json')
c.update(ready=True,pending=[],execution_boundary='Reviewed candidate application completed on the separate concise copy. This contract is ready for independent workflow review; its sealer requires fresh complete main and isolated foundation terminal success before any metadata operation. No fresh audit success is asserted here.')
for p in c['package_manifests']:
 mp=R/p['path'];assert sha(mp)==p['sha256']
 for rel,h in read(mp)['files'].items():assert sha(mp.parent/rel)==h
out=W/'workflow-contract.json';assert not out.exists();out.write_text(json.dumps(c,indent=2)+'\n');print(sha(out))
