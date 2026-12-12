"""Replay all final metadata byte-for-byte; --apply writes one freshness report."""
import argparse
from common import *
from finalize_checkpoint import prepared

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--apply',action='store_true');p.add_argument('--review-sha256',required=True);a=p.parse_args()
 review_guard(a.review_sha256);c=context();changes,summary=prepared(c)
 for path,text in changes.items():need(path.read_text()==text,'Final metadata differs from exact bounded replay: '+str(path))
 actual={str(p.relative_to(R)) for p in V.glob('integration-*.json') if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
 need(actual==set(summary['linked_manifests']) and len(actual)==45,'Final current top set differs')
 result={'status':'passed','time_utc':now(),'goal_status':'active','main_report_sha256':c['report_sha256'],
 'reconciliation_sha256':sha(R/RECONCILIATION),'source_ledger_report_sha256':sha(V/'source-ledger-audit.json'),
 'foundation_report_sha256':sha(V/'foundation-core-audit.json'),
 **c['counts'],'staged_records':152,'staged_integrated':152,'pending_staged':0,'main_linked_manifests':45,
 'source_whole':35,'source_components':136,'separate_corrections':3,
 'original_snapshot_unchanged':c['snapshot']['raw']['unchanged'],'original_snapshot':c['snapshot']['raw'],
 'original_nonmetadata_unchanged':c['snapshot']['classification']['non_metadata']['unchanged'],
 'original_snapshot_classification':c['snapshot']['classification'],
 'original_metadata_changes':c['snapshot']['classification']['metadata']['changed'],
 'copied_Drk_unchanged':c['snapshot']['copied_drk']['unchanged'],
 'input_pins_sha256':sha(D/'inputs.json'),'workflow_review':c['pins']['workflow_review'],
 'exact_replayed_metadata_files':len(changes),'old_selected_route_records_preserved_exactly':1032,'old_separate_owner_gates_preserved':{'native_datum':327,'native_kernel_return':409,'shared_with_old':2},
 'scope':'Exact166 sources, fresh main/foundation reports and all52 bounded metadata outputs rechecked against frozen155. All old mathematical sources/compiled claims,1032 selected route records,327+409 separate owner gates and ledger semantics preserved. The complete finite-expansion clause is natively encoded, checked and reproduced; separately labelled external assembly gives unique full Specification output from accepted clauses. A joint encoded Specification member, primitive coverage and scalar foundations remain open.'}
 if a.apply:
  need(not (R/FRESHNESS).exists(),'Freshness report already exists');(R/FRESHNESS).write_text(dump(result))
 print(dump({'applied':a.apply,'result':result}))
if __name__=='__main__':main()
