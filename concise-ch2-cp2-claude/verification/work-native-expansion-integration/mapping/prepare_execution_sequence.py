"""Prepare exact nine-step sequence and root-only runner; never execute the workflow."""
from pathlib import Path
import hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';D=T/'mapping';W=D/'workflow';Y=R/'verification/work-native-kernel-return'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
review=read(W/'independent-review.json');assert review['status']=='passed' and review['unresolved']==[]
assert review['workflow_contract_sha256']==sha(W/'workflow-contract.json') and read(W/'workflow-contract.json')['ready']
for n,h in review['reviewed_helpers'].items():assert sha(W/n)==h
app=read(T/'application-result.json');assert app['status']=='applied-awaiting-fresh-main-audit' and app['source_count']==166
foundation=read(T/'foundation-audit/result.json');assert foundation['status']=='passed' and foundation['exit_code']==0 and foundation['source_hashes_unchanged']
assert foundation['application_sha256']==sha(T/'application-result.json') and foundation['foundation_report_sha256']==sha(R/'verification/foundation-core-audit.json')
steps=[]
for label,helper,apply in [('seal-preview','seal_inputs.py',False),('seal-apply','seal_inputs.py',True),('ledger-preview','refresh_source_evidence.py',False),('ledger-apply','refresh_source_evidence.py',True),('source-check',None,False),('finalize-preview','finalize_checkpoint.py',False),('finalize-apply','finalize_checkpoint.py',True),('freshness-preview','check_final_freshness.py',False),('freshness-apply','check_final_freshness.py',True)]:
 i=len(steps)+1;argv=['python3',str(W/helper),'--review-sha256',sha(W/'independent-review.json')] if helper else ['python3',str(R/'scripts/check_source_ledger.py')]
 if apply:argv.append('--apply')
 steps.append({'step':i,'label':label,'argv':argv,'cwd':str(R),'stdout_path':str(D/'workflow-execution'/f'{i:02d}-{label}.log'),'require_exit_code':0})
s={'status':'reviewed-command-sequence-not-executed','workflow_contract_sha256':sha(W/'workflow-contract.json'),'workflow_review_sha256':sha(W/'independent-review.json'),'preconditions':['Root actual main-audit/result.json terminal0 with unchanged166 source pins','Root actual foundation-audit/result.json terminal0 with unchanged166 source pins','Stop immediately after any failed predecessor step'],'steps':steps,
 'preserve_outputs':['mapping/workflow/inputs.json','mapping/workflow/pre-finalization-staged-drafts.json','all nine stdout logs','verification/source-ledger-audit.json','verification/integration-native-finite-expansion-reconciliation.json','verification/integration-native-finite-expansion-final-freshness.json'],
 'independent_final_review':{'owner':'mapping; independent static review by direct_scope','script':str(D/'final-state-review/review_final_state.py'),'argument':'--main-report-sha256','value':'Exact root observed successful fresh main166 report SHA, not baseline155','when':'After all nine steps pass; sealed reviewer inputs and independent static approval required'},
 'main_execution_claimed':False,'expected_finalizer_outputs':52,'expected_stages':152,'expected_top_links':45,'application_result_sha256':sha(T/'application-result.json'),'foundation_report_observed_sha256':sha(R/'verification/foundation-core-audit.json')}
p=D/'workflow-command-sequence.json';assert not p.exists();p.write_text(json.dumps(s,indent=2)+'\n')
runner=(Y/'run_finalization.py').read_text();oldseq=sha(Y/'mapping/workflow-command-sequence.json');assert runner.count(oldseq)==1
runner=runner.replace(oldseq,sha(p));out=T/'run_finalization.py';assert not out.exists();compile(runner,str(out),'exec');out.write_text(runner)
print(json.dumps({'sequence_sha256':sha(p),'runner_sha256':sha(out),'executed':False},indent=2))
