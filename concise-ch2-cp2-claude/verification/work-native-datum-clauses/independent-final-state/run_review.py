from pathlib import Path
import json,hashlib,subprocess,time,sys
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
MAIN='080969340e6d7afbc9c23825f3ab3fb613d562bb1696b21992324c0a4537411b'
assert sha(D/'review_final_state.py')=='6526e559a158dd07563a295289218737fe1e2d1026ac4c1810f9e163a9fa9ecc'
assert sha(D/'reviewer-inputs.json')=='73e90fc5e147631101bce8bf952290f91e38343e2bb638b1a607bcf9c9dab4df'
review=N/'mapping/independent-final-state-reviewer-static-review.json';assert sha(review)=='cec27f2f188093b74ce91ac6bc830532b957eb2f47ef116ba172e9ba67189729'
assert not (D/'final-state-review.json').exists() and not (D/'execution-result.json').exists()
assert sha(R/'verification/concise-audit.json')==MAIN
fresh=R/'verification/integration-native-datum-clauses-final-freshness.json';assert read(fresh)['status']=='passed' and read(fresh)['main_report_sha256']==MAIN
paths=[D/'run_review.py',D/'review_final_state.py',D/'reviewer-inputs.json',review]
paths += [R/x for x in ['verification/concise-audit.json','verification/concise-dependencies-raw.json','verification/foundation-core-audit.json','verification/integration-native-datum-clauses-reconciliation.json','verification/integration-native-datum-clauses-final-freshness.json','verification/source-ledger-audit.json','provenance/compact-dual-source-ledger.json','verification/staged-drafts.json']]
paths += [N/x for x in ['main-audit/result.json','foundation-audit/result.json','mapping/workflow/inputs.json']]
pins={str(p.relative_to(R)):sha(p) for p in paths};(D/'execution-inputs.json').write_text(json.dumps({'main_report_sha256':MAIN,'files':pins},indent=2)+'\n')
cmd=[sys.executable,str(D/'review_final_state.py'),'--main-report-sha256',MAIN];start=time.monotonic()
with (D/'execution.log').open('w') as log:p=subprocess.run(cmd,cwd=D,stdout=log,stderr=subprocess.STDOUT)
for rel,h in pins.items():assert sha(R/rel)==h,rel
out={'exit_code':p.returncode,'seconds':time.monotonic()-start,'command':cmd,'inputs_sha256':sha(D/'execution-inputs.json'),'all_bound_files_unchanged':True,'main_report_sha256':MAIN,'main_files_written':False,'original_files_written':False}
if (D/'final-state-review.json').exists():out['review_sha256']=sha(D/'final-state-review.json')
(D/'execution-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True);print((D/'execution.log').read_text(),flush=True);raise SystemExit(p.returncode)
