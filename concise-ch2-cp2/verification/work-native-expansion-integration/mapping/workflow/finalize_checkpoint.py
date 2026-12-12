"""Prepare bounded native defining-clause metadata; only root may invoke --apply."""
from copy import deepcopy
import argparse
from common import *
from documentation import changes as documentation_changes
from refresh_source_evidence import prepare as prepare_ledger

NOTE_SCOPE=('A complete all-index/all-finite-expansion kernel-transport Problem is encoded, '
 'generically checked and interpreted over actual scalar-section rows, including arbitrary '
 'finite lists and the empty list. Exact proof/problem numeral sections, every original '
 'source section and all valuation registers persist through the same reproductive datum '
 'and exact history. A separately labelled external assembly proves unique full Specification '
 'output from arbitrary accepted companion and expansion proofs, sharing one companion and '
 'one output across its clauses. This assembly is not one jointly encoded and checked '
 'Specification member. Exact inherited scalar/section/admission/history dependencies remain; '
 'input admission foundations, primitive realization coverage and scalar/logical foundations '
 'remain open. No old mathematical source, statement or proof is replaced.')

def prepared(c):
 pins,current,report_sha=c['pins'],c['current'],c['report_sha256']
 expected_ledger=prepare_ledger(B/LEDGER)[1]
 need(read(R/LEDGER)==expected_ledger,'Ledger differs from exact permitted155-to166 evidence refresh')
 source_audit=read(V/'source-ledger-audit.json')
 need(source_audit['status']=='passed' and source_audit['ledger_sha256']==sha(R/LEDGER) and source_audit['concise_audit_sha256']==report_sha,'Fresh source-ledger audit required')
 need(source_audit['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py'),'Source audit checker stale')
 need((source_audit['whole_assertions_proved'],source_audit['checked_component_records'],source_audit['checked_correction_records'])==(35,136,3),'Source coverage changed')
 need(source_audit['whole_assertions_proved_by_source']=={'CDI':33,'FPL':2},'Per-source mapping counts changed')
 need(source_audit['named_environment_count']+source_audit['unnumbered_item_count']==695,'Full source inventory differs')
 need(sha(D/'pre-finalization-staged-drafts.json')==pins['pre_finalization_stages_sha256'],'Staged input snapshot changed')
 stages=read(D/'pre-finalization-staged-drafts.json');oldstages=read(B/'verification/staged-drafts.json');oldby={e['path']:e for e in oldstages}
 need(len(stages)==152 and len(oldby)==141,'Stage counts changed')
 need({e['path']:e['intended_successor'] for e in stages if 'integrated_successor' not in e}==pins['pending_stages'],'Pending stage identities changed')
 for entry in stages:
  need(sha(rooted(entry['path']))==entry['sha256'],'Frozen staged source changed')
  previous=entry.get('integrated_successor');target=previous['path'] if previous else entry['intended_successor']
  if previous:
   need(entry==oldby[entry['path']],'Old stage input differs from frozen baseline')
   need(previous['source_sha256']==current[target],'Old stage source successor changed')
  else:
   need(target==pins['pending_stages'][entry['path']] and entry['sha256']==current[target],'New staged source mismatch')
   entry['historical_check_status']=entry['status'];entry['historical_scope']=entry['scope']
   entry['status']='historical-checked-draft-with-integrated-successor'
   entry['scope']='Historical checked draft with an audited canonical successor; original bytes and proof scope remain preserved and are not counted twice.'
  entry['integrated_successor']={'path':target,'source_sha256':current[target],
   'verification_status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
   'report':REPORT,'report_sha256':report_sha}
  for link in entry.get('additional_integrated_successors',[]):
   need(link['source_sha256']==current[link['path']],'Old additional stage source changed')
   if 'report' in link:need(link['report']==REPORT,'Unexpected additional report path');link['report_sha256']=report_sha
 need(all('integrated_successor' in e for e in stages),'Stage integration incomplete')
 changes={V/'staged-drafts.json':dump(stages)}
 baseline_links=c['baseline_manifest']['manifest_current_links'];need(len(baseline_links)==44,'Old top count differs')
 linked=[]
 for rel in sorted(baseline_links):
  data=read(B/rel);previous=deepcopy(data['main_integration_audit'])
  need(all(current[p]==h for p,h in previous['source_sha256'].items()),'Old top source scope changed')
  data.setdefault('historical_main_integration_audits',[]).append(previous)
  data['pre_native_finite_expansion_manifest']={'path':str((B/rel).relative_to(R)),'sha256':sha(B/rel)}
  data['native_finite_expansion_checkpoint']={'report':REPORT,'report_sha256':report_sha,'scope':NOTE_SCOPE}
  data['main_integration_audit']={'status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
   'report':REPORT,'report_sha256':report_sha,'source_sha256':deepcopy(previous['source_sha256'])}
  changes[R/rel]=dump(data);linked.append(rel)
 top=deepcopy(read(rooted(c['application_inputs']['top_manifest']['source'])))
 need(top['ready'] is True and top['pending']==[],'New top unsealed')
 need(top['source_sha256']=={p:current[p] for p in NEW_SOURCES},'New top eleven-source scope differs')
 top['historical_direct_check_status']=top['status'];top['status']='full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed'
 top['main_integration_audit']={'status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
  'report':REPORT,'report_sha256':report_sha,'source_sha256':deepcopy(top['source_sha256'])}
 changes[R/NEW_TOP]=dump(top);linked.append(NEW_TOP);need(len(linked)==45,'Expected45 current top links')
 changes.update(documentation_changes(c))
 snap=c['snapshot']
 summary={'status':'passed','time_utc':pins['sealed_utc'],'goal_status':'active','report_sha256':report_sha,
  'source_sha256':current,**c['counts'],
  'preserved_old_owned_declarations':5926,'old_mathematical_source_changes':[],
  'old_proof_body_changes':[],'old_ownership_transfers':[],'old_renames_or_retirements':[],
  'new_source_modules':sorted(NEW_SOURCES),'old_preservation_evidence':c['contract']['old_preservation'],'old_selected_route_records_preserved_in_baseline':1032,'old_selected_route_records_exact':1032,'preserved_old_native_datum_owner_gates':327,'preserved_old_native_kernel_return_owner_gates':409,'preserved_old_shared_owner_gates':2,
  'staged_total':len(stages),'staged_integrated':len(stages),'pending_staged':0,
  'old_stages_with_new_proof_successor':[],'main_linked_manifests':len(linked),'linked_manifests':sorted(linked),
  'old_manifests_with_new_proof_successor':{},
  'ledger_whole':35,'ledger_components':136,'checked_corrections':3,'whole_by_source':source_audit['whole_assertions_proved_by_source'],
  'new_whole_source_assertions':0,'new_internal_finite_expansion_problem_schemas':1,'external_full_specification_assembly':True,'joint_encoded_specification_member':False,'preserved_internal_kernel_return_problem_schemas':2,'preserved_internal_unique_pair_problem_schemas':1,'preserved_internal_geometric_formula_schemas':1,'execution_faces':[False,True],
  'native_finite_expansion_context_diagnostics':c['report'][c['contract']['native_audit_key']]['diagnostics'],
  'source_ledger_report_sha256':sha(V/'source-ledger-audit.json'),'foundation_report_sha256':sha(V/'foundation-core-audit.json'),
  'type_boundary_sha256':sha(V/'concise-completeness-type-axioms.json'),
  'original_snapshot_unchanged':snap['raw']['unchanged'],'original_snapshot':snap['raw'],
  'original_nonmetadata_unchanged':snap['classification']['non_metadata']['unchanged'],
  'original_snapshot_classification':snap['classification'],'original_metadata_changes':snap['classification']['metadata']['changed'],
  'copied_Drk_unchanged':snap['copied_drk']['unchanged'],'snapshot_metadata_adjustment':pins['snapshot_metadata_adjustment'],
  'workflow_review':pins['workflow_review'],'input_pins_sha256':sha(D/'inputs.json'),
  'helper_sha256':{n:sha(D/n) for n in sorted(HELPERS)},
  'documentation_sha256':{p:hashlib.sha256(changes[R/p].encode()).hexdigest() for p in DOCS},
  'scope':NOTE_SCOPE+' No Mathlib/scalar foundation elimination, unrestricted completeness or primitive fixed-point uniqueness is claimed. No finite-sample phase or nondegeneracy experiment is integrated.'}
 changes[R/RECONCILIATION]=dump(summary)
 need(len(changes)==52 and set(changes)=={V/'staged-drafts.json',R/RECONCILIATION,*(R/p for p in DOCS),*(R/p for p in linked)},'Unexpected finalizer write set')
 return changes,summary

def require_prestate(c):
 need(sha(V/'staged-drafts.json')==c['pins']['pre_finalization_stages_sha256'],'Stages changed before finalization')
 for rel in c['baseline_manifest']['manifest_current_links']:need(sha(R/rel)==sha(B/rel),'Old top changed before finalization: '+rel)
 need(sha(R/NEW_TOP)==c['pins']['pre_finalization_top_sha256'],'New top changed before finalization')
 for rel,h in c['pins']['documentation_sha256'].items():need(sha(R/rel)==h,'Documentation changed before finalization')
 need(not (R/RECONCILIATION).exists(),'Reconciliation already exists')
 actual={str(p.relative_to(R)) for p in V.glob('integration-*.json') if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
 need(actual==set(c['baseline_manifest']['manifest_current_links']),'Unreviewed current top appeared')

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--apply',action='store_true');p.add_argument('--review-sha256',required=True);a=p.parse_args()
 review_guard(a.review_sha256);c=context();require_prestate(c);changes,summary=prepared(c);require_prestate(c)
 if a.apply:
  for path,text in changes.items():rooted(str(path.relative_to(R))).write_text(text)
 print(dump({'applied':a.apply,'files':len(changes),'paths':[str(p.relative_to(R)) for p in sorted(changes)],'summary':summary}))
if __name__=='__main__':main()
