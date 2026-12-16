"""Seal read-only final166 reviewer against actual applied/reviewed inputs."""
from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';D=T/'mapping/final-state-review';W=T/'mapping/workflow'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert not (D/'reviewer-inputs.json').exists()
workflow=read(W/'independent-review.json');assert workflow['status']=='passed' and workflow['unresolved']==[] and workflow['workflow_contract_sha256']==sha(W/'workflow-contract.json')
for n,h in workflow['reviewed_helpers'].items():assert sha(W/n)==h
app=read(T/'application-result.json');review=read(T/'application-review.json');assert app['source_count']==166 and app['status']=='applied-awaiting-fresh-main-audit' and review['status']=='passed' and review['changes']==app['changes']
f=read(T/'foundation-audit/result.json');assert f['status']=='passed' and f['exit_code']==0 and f['source_hashes_unchanged'] and f['application_sha256']==sha(T/'application-result.json') and f['foundation_report_sha256']==sha(R/'verification/foundation-core-audit.json')
files=[T/n for n in ['application-inputs.json','application-result.json','application-review.json','apply_candidate.py','run_main_audit.py','run_foundation_audit.py','run_finalization.py','mapping/workflow-command-sequence.json','foundation-audit/result.json','mapping/workflow/workflow-contract.json','mapping/workflow/independent-review.json','mapping/checker-review/final-independent-review.json','canonical-source-cohort.json']]
files+=[R/'verification/foundation-core-audit.json',R/'verification/native-finite-expansion-baseline/manifest.json']
files += [W/n for n in workflow['reviewed_helpers']]
files += [R/'verification'/f'native-finite-expansion{x}-checkpoint/manifest.json' for x in ['', '-canonical','-preservation','-checker']]
files += [R/'verification/native-finite-expansion-checker-checkpoint/old-prefix-expansion-contract.json']
inputs={'ready':True,'pending':[],'files':{str(p.relative_to(R)):sha(p) for p in files},'scope':'Sealed static166 final-state inputs. Fresh main report supplied explicitly only after root main166 and all nine metadata steps pass; no main166 completion claim here.'}
(D/'reviewer-inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
p=D/'review_final_state.py';old=p.read_text();assert old.count('REVIEW_INPUTS_SHA=None')==1
(D/'review_final_state_unsealed.py.txt').write_text(old)
new=old.replace('REVIEW_INPUTS_SHA=None','REVIEW_INPUTS_SHA='+repr(sha(D/'reviewer-inputs.json')));compile(new,str(p),'exec');p.write_text(new)
print(json.dumps({'reviewer_sha256':sha(p),'inputs_sha256':sha(D/'reviewer-inputs.json'),'input_count':len(files),'executed':False},indent=2))
