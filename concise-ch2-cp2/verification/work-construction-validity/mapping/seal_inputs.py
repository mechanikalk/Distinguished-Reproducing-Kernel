"""Seal exact fresh main evidence; default previews, --apply writes private inputs only."""
from pathlib import Path
import argparse
from common import *

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--apply',action='store_true');p.add_argument('--review-sha256',required=True);a=p.parse_args()
 review=review_guard(a.review_sha256)
 app_inputs=read(Q/'application-inputs.json')
 need(sha(Q/'application-inputs.json')=='8ebe5f1e47d4cee32ef951e5ddaa0c3b1e0da3273f8369d21e29879af290c84e','Reviewed application input changed')
 packages=[f'verification/incidence-validity-{name}-checkpoint/manifest.json' for name in ['bridge','proof-replacement','candidate','checker']]
 immutable=dict(app_inputs['evidence'])
 for path in [Q/'application-inputs.json',Q/'application-result.json',Q/'apply_candidate.py',Q/'application-review.json']:
  immutable[str(path.relative_to(R))]=sha(path)
 immutable[review['path']]=review['sha256']
 immutable[str((D/'baseline111-local-raw.json').relative_to(R))]='82eea74d4cdb74330a4e243c60e98f69d7a8f044b904ee82e5ad2452ab1607bf'
 pins={'ready':True,'pending':[],'sealed_utc':now(),'baseline_manifest_sha256':app_inputs['baseline_manifest_sha256'],
 'main_report_sha256':sha(R/REPORT),'immutable_files':immutable,'package_manifests':packages,
 'workflow_review':review,'snapshot_metadata_adjustment':{'path':'verification/work-calibration-bisector/metadata-audit-adjustment.json','sha256':'bf0e8ef1ad207b2bb07a10d4b5b0d9db86812e7fb2be6f6d21d4fc11fc0d08e4'},
 'foundation_report_sha256':read(B/'verification/integration-calibration-bisector-reconciliation.json')['foundation_report_sha256'],
 'pre_finalization_stages_sha256':sha(V/'staged-drafts.json'),
 'pre_finalization_top_sha256':sha(R/NEW_TOP),'documentation_sha256':{x:sha(R/x) for x in DOCS}}
 c=context(pins)
 for rel,h in pins['documentation_sha256'].items():need(sha(B/rel)==h,'Documentation changed before sealing')
 stages=read(V/'staged-drafts.json');old=read(B/'verification/staged-drafts.json');oldby={e['path']:e for e in old}
 need(len(stages)==95 and len(old)==90 and len({e['path'] for e in stages})==95,'Stage census differs')
 need(all(e==oldby[e['path']] for e in stages if e['path'] in oldby),'Old stages changed before sealing')
 pending={e['path']:e['intended_successor'] for e in stages if 'integrated_successor' not in e}
 need(pending=={x['stage']:x['target'] for x in app_inputs['sources']},'Five pending stages differ')
 need(sha(R/NEW_TOP)==app_inputs['top_manifest']['sha256'],'New top differs from reviewed candidate')
 oldlinks=c['baseline_manifest']['manifest_current_links']
 for path in oldlinks:need(sha(R/path)==sha(B/path),'Old integration manifest changed before sealing: '+path)
 pins['pending_stages']=pending
 if a.apply:
  need(not (D/'inputs.json').exists() and not (D/'pre-finalization-staged-drafts.json').exists(),'Inputs already sealed')
  (D/'pre-finalization-staged-drafts.json').write_bytes((V/'staged-drafts.json').read_bytes())
  (D/'inputs.json').write_text(dump(pins))
 print(dump({'applied':a.apply,'inputs':pins}))
if __name__=='__main__':main()
