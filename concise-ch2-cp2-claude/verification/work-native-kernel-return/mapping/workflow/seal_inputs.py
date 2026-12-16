"""Seal exact fresh main evidence; --apply writes private inputs only."""
import argparse
from common import *

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--apply',action='store_true');p.add_argument('--review-sha256',required=True);a=p.parse_args()
 review=review_guard(a.review_sha256);contract=read(D/'workflow-contract.json')
 need(contract['ready'] and contract['pending']==[],'Workflow contract incomplete')
 app_inputs=read(Q/'application-inputs.json')
 need(sha(Q/'application-inputs.json')==contract['application_inputs_sha256'],'Reviewed application inputs changed')
 immutable=dict(app_inputs['evidence'])
 for path in [Q/'application-inputs.json',Q/'application-result.json',Q/'apply_candidate.py',Q/'application-review.json',D/'workflow-contract.json']:
  immutable[str(path.relative_to(R))]=sha(path)
 immutable[review['path']]=review['sha256']
 def bind(value):
  if isinstance(value,dict):
   if set(value)>={'path','sha256'} and isinstance(value['path'],str) and isinstance(value['sha256'],str):
    immutable[value['path']]=sha(pin(value))
   for child in value.values():bind(child)
  elif isinstance(value,list):
   for child in value:bind(child)
 bind(contract)
 # These files belong to the just-completed main audit and remain fixed while
 # source-ledger/stage/top metadata is subsequently refreshed.
 for name in ['concise-audit.json','concise-audit.log','concise-dependencies-raw.json',
              'concise-dependencies.json','concise-signatures.txt','concise-imports.json',
              'concise-completeness-type-axioms.json','foundation-core-audit.json',
              'foundation-core-audit.log','foundation-core-axioms.json']:
  path=V/name;immutable[str(path.relative_to(R))]=sha(path)
 for area in ['main-audit','foundation-audit']:
  path=Q/area/'result.json';immutable[str(path.relative_to(R))]=sha(path)
 bm=read(B/'manifest.json')
 pins={'ready':True,'pending':[],'sealed_utc':now(),
 'workflow_contract_sha256':sha(D/'workflow-contract.json'),
 'main_report_sha256':sha(R/REPORT),'immutable_files':immutable,'workflow_review':review,
 'snapshot_metadata_adjustment':contract['snapshot_metadata_adjustment'],
 'foundation_report_sha256':sha(V/'foundation-core-audit.json'),
 'pre_finalization_stages_sha256':sha(V/'staged-drafts.json'),
 'pre_finalization_top_sha256':sha(R/NEW_TOP),'documentation_sha256':{x:sha(R/x) for x in DOCS}}
 c=context(pins)
 for rel,h in pins['documentation_sha256'].items():need(sha(B/rel)==h,'Documentation changed before sealing')
 stages=read(V/'staged-drafts.json');old=read(B/'verification/staged-drafts.json');oldby={e['path']:e for e in old}
 need(len(stages)==141 and len(old)==126 and len({e['path'] for e in stages})==141,'Stage census differs')
 need(all(e==oldby[e['path']] for e in stages if e['path'] in oldby),'Old stages changed before sealing')
 pending={e['path']:e['intended_successor'] for e in stages if 'integrated_successor' not in e}
 need(pending==contract['new_stage_targets']=={x['stage']:x['target'] for x in app_inputs['sources']},'Fifteen pending stage identities differ')
 need(sha(R/NEW_TOP)==app_inputs['top_manifest']['sha256']==sha(rooted(app_inputs['top_manifest']['source'])),'New top differs from reviewed candidate')
 top=read(R/NEW_TOP);need(top['ready'] is True and top['pending']==[],'New top evidence not sealed')
 for path in bm['manifest_current_links']:need(sha(R/path)==sha(B/path),'Old integration manifest changed before sealing: '+path)
 need(sha(R/LEDGER)==sha(B/LEDGER),'Ledger changed before sealing')
 pins['pending_stages']=pending
 if a.apply:
  need(not (D/'inputs.json').exists() and not (D/'pre-finalization-staged-drafts.json').exists(),'Inputs already sealed')
  (D/'pre-finalization-staged-drafts.json').write_bytes((V/'staged-drafts.json').read_bytes())
  (D/'inputs.json').write_text(dump(pins))
 print(dump({'applied':a.apply,'inputs':pins}))
if __name__=='__main__':main()
