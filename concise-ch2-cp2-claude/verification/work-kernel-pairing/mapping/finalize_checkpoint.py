"""Prepare bounded metadata reconciliation; only root may invoke --apply."""
from copy import deepcopy
import argparse
from common import *
from documentation import changes as documentation_changes
from refresh_source_evidence import prepare as prepare_ledger

NOTE_SCOPE=('Six public arithmetic/carried proof bodies now use checked coefficient validity. '
 'The old sixteen-owner incidence-validity implementation is split into a five-owner '
 'facade and eleven-owner base, preserving ten public names under ownership transfer; '
 'one private helper is renamed and explicitly re-elaborated, and its generic caller '
 'changes that helper reference. Historical proof claims describe their frozen bytes. '
 'Kernel-compatible sesquilinear pairings are classified up to c cubed equal to one; '
 'the anchor-normalized pairing is unique and Hermitian, with invariant projectors, '
 'quadrance and spread. Original scalar/chart/ball domains and foundations remain.')
EXPECTED_TOPS={'integration-compact-projection-optimality.json',
 'integration-compatible-certificate.json','integration-signed-incidence.json',
 'integration-incidence-validity.json'}
EXPECTED_STAGES={'staging/CarriedArithmetic.lean','staging/IncidenceValidityDraft.lean'}

def successor_note(c,paths):
 out={'sources':{p:{'old_source_sha256':c['baseline']['source_sha256'][p],
          'source_sha256':c['current'][p]} for p in sorted(paths)},
 'changed_public_proof_declarations':[n for n in c['changed_bodies'] if any(n.startswith(p[:-5].replace('/','.')+'.') for p in paths)],
 'preservation_evidence':c['contract']['lower_preservation_manifest'],'scope':NOTE_SCOPE}
 if HIGH_SOURCE in paths:
  lower=c['lower_contract']
  out['module_split']={'old_owned_declarations':16,
   'current_owner_partition':{'Concise.IncidenceValidity':5,'Concise.IncidenceValidityBase':11},
   'additional_current_source':{'path':BASE_SOURCE,'source_sha256':c['current'][BASE_SOURCE]},
   'public_ownership_transfers':[n for n in lower['transferred_old_names'] if not n.startswith('_private.')],
   'private_helper_rename':lower['private_rename'],
   'private_helper_reelaboration':lower['private_helper_reelaboration'],
   'generic_helper_reference_change':lower['generic_helper_reference_change'],
   'scope':'Original sixteen-owner package claims are historical. The current public API is supplied jointly by facade and base; private proof-body identity is not asserted.'}
 return out
 return out

def prepared(c):
 pins,current,report_sha=c['pins'],c['current'],c['report_sha256']
 expected_ledger=prepare_ledger(B/LEDGER)[1]
 need(read(R/LEDGER)==expected_ledger,'Ledger differs from exact permitted112-to119 evidence refresh')
 source_audit=read(V/'source-ledger-audit.json')
 need(source_audit['status']=='passed' and source_audit['ledger_sha256']==sha(R/LEDGER) and source_audit['concise_audit_sha256']==report_sha,'Fresh source-ledger audit required')
 need(source_audit['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py'),'Source audit checker stale')
 need((source_audit['whole_assertions_proved'],source_audit['checked_component_records'],source_audit['checked_correction_records'])==(35,136,3),'Source coverage changed')
 need(source_audit['whole_assertions_proved_by_source']=={'CDI':33,'FPL':2},'Per-source mapping counts changed')
 need(source_audit['named_environment_count']+source_audit['unnumbered_item_count']==695,'Full source-record inventory differs')
 need(sha(D/'pre-finalization-staged-drafts.json')==pins['pre_finalization_stages_sha256'],'Staged input snapshot changed')
 stages=read(D/'pre-finalization-staged-drafts.json');oldstages=read(B/'verification/staged-drafts.json');oldby={e['path']:e for e in oldstages}
 need(len(stages)==105 and len(oldby)==95,'Stage counts changed')
 need({e['path']:e['intended_successor'] for e in stages if 'integrated_successor' not in e}==pins['pending_stages'],'Pending stage identity changed')
 affected_stages=[]
 for entry in stages:
  need(sha(rooted(entry['path']))==entry['sha256'],'Frozen staged source changed')
  previous=entry.get('integrated_successor');target=previous['path'] if previous else entry['intended_successor']
  if previous:
   need(entry==oldby[entry['path']],'Old stage input differs from frozen baseline')
   if previous['source_sha256']!=current[target]:
    need(target in CHANGED and previous['source_sha256']==c['baseline']['source_sha256'][target],'Unexpected changed stage source')
    entry.setdefault('historical_integrated_successors',[]).append(deepcopy(previous))
    entry['kernel_pairing_successor_note']=successor_note(c,{target});affected_stages.append(entry['path'])
  else:
   need(target==pins['pending_stages'][entry['path']] and entry['sha256']==current[target],'New staged source mismatch')
   entry['historical_check_status']=entry['status'];entry['historical_scope']=entry['scope']
   entry['status']='historical-checked-draft-with-integrated-successor'
   entry['scope']='Historical checked draft with an audited canonical successor; original bytes and proof scope remain preserved and are not counted twice.'
  entry['integrated_successor']={'path':target,'source_sha256':current[target],
   'verification_status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
   'report':REPORT,'report_sha256':report_sha}
  if entry['path']=='staging/IncidenceValidityDraft.lean':
   additional=entry.setdefault('additional_integrated_successors',[])
   need(not any(link['path']==BASE_SOURCE for link in additional),'Base successor already present')
   additional.append({'path':BASE_SOURCE,'source_sha256':current[BASE_SOURCE],
    'role':'Lower eleven-owner portion of the original sixteen-owner bridge; ten public ownership transfers plus one renamed/re-elaborated private helper.',
    'verification_status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
    'report':REPORT,'report_sha256':report_sha})
  for link in entry.get('additional_integrated_successors',[]):
   need(link['source_sha256']==current[link['path']],'Unexpected additional stage source change')
   if 'report' in link:need(link['report']==REPORT,'Unexpected additional report path');link['report_sha256']=report_sha
 need(set(affected_stages)==EXPECTED_STAGES,'Exact two old proof-successor stages differ')
 need(all('integrated_successor' in e for e in stages),'Stage integration incomplete')
 changes={V/'staged-drafts.json':dump(stages)}
 baseline_links=c['baseline_manifest']['manifest_current_links'];need(len(baseline_links)==40,'Old top count differs')
 affected_tops={};linked=[]
 for rel in sorted(baseline_links):
  data=read(B/rel);previous=deepcopy(data['main_integration_audit']);paths=list(previous['source_sha256'])
  altered={p for p,h in previous['source_sha256'].items() if current[p]!=h}
  need(altered<=CHANGED,'Unexpected old top source change')
  if altered:
   data['kernel_pairing_proof_successor']=successor_note(c,altered);affected_tops[Path(rel).name]=sorted(altered)
  data.setdefault('historical_main_integration_audits',[]).append(previous)
  data['pre_kernel_pairing_manifest']={'path':str((B/rel).relative_to(R)),'sha256':sha(B/rel)}
  data['kernel_pairing_checkpoint']={'report':REPORT,'report_sha256':report_sha,'scope':NOTE_SCOPE}
  if rel=='verification/integration-incidence-validity.json':
   need(BASE_SOURCE not in paths,'Base already in old integration scope');paths.append(BASE_SOURCE)
  data['main_integration_audit']={'status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
   'report':REPORT,'report_sha256':report_sha,'source_sha256':{p:current[p] for p in paths}}
  changes[R/rel]=dump(data);linked.append(rel)
 need(set(affected_tops)==EXPECTED_TOPS,'Exact four affected old top set differs')
 top=deepcopy(read(rooted(c['application_inputs']['top_manifest']['source'])))
 need(top['source_sha256']=={p:current[p] for p in CHANGED|NEW_SOURCES},'New top ten-source scope differs')
 top['historical_direct_check_status']=top['status'];top['status']='full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed'
 top['main_integration_audit']={'status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed',
  'report':REPORT,'report_sha256':report_sha,'source_sha256':deepcopy(top['source_sha256'])}
 changes[R/NEW_TOP]=dump(top);linked.append(NEW_TOP);need(len(linked)==41,'Expected41 current top links')
 changes.update(documentation_changes(c))
 snap=c['snapshot']
 summary={'status':'passed','time_utc':pins['sealed_utc'],'goal_status':'active','report_sha256':report_sha,
  'source_sha256':current,**c['counts'],
  'changed_public_proof_bodies':c['changed_bodies'],
  'preserved_lower_owned_declarations':c['lower_preservation']['compared_owned_declarations'],
  'public_ownership_transfers':[n for n in c['lower_contract']['transferred_old_names'] if not n.startswith('_private.')],
  'private_helper_rename_and_reelaboration':c['lower_contract']['private_helper_reelaboration'],
  'generic_helper_reference_change':c['lower_contract']['generic_helper_reference_change'],
  'incidence_validity_current_owner_partition':{'Concise.IncidenceValidity':5,'Concise.IncidenceValidityBase':11},
  'changed_source_modules':sorted(CHANGED),'new_source_modules':sorted(NEW_SOURCES),
  'staged_total':len(stages),'staged_integrated':len(stages),'pending_staged':0,
  'old_stages_with_new_proof_successor':affected_stages,'main_linked_manifests':len(linked),'linked_manifests':sorted(linked),
  'old_manifests_with_new_proof_successor':affected_tops,
  'ledger_whole':35,'ledger_components':136,'checked_corrections':3,'whole_by_source':source_audit['whole_assertions_proved_by_source'],
  'source_ledger_report_sha256':sha(V/'source-ledger-audit.json'),'foundation_report_sha256':sha(V/'foundation-core-audit.json'),
  'type_boundary_sha256':sha(V/'concise-completeness-type-axioms.json'),
  'original_snapshot_unchanged':snap['raw']['unchanged'],'original_snapshot':snap['raw'],
  'original_nonmetadata_unchanged':snap['classification']['non_metadata']['unchanged'],
  'original_snapshot_classification':snap['classification'],'original_metadata_changes':snap['classification']['metadata']['changed'],
  'copied_Drk_unchanged':snap['copied_drk']['unchanged'],'snapshot_metadata_adjustment':pins['snapshot_metadata_adjustment'],
  'workflow_review':pins['workflow_review'],'input_pins_sha256':sha(D/'inputs.json'),
  'helper_sha256':{n:sha(D/n) for n in sorted(HELPERS)},
  'documentation_sha256':{p:hashlib.sha256(changes[R/p].encode()).hexdigest() for p in DOCS},
  'current_power_data_dependencies':c['report']['incidence_validity_audit']['unchanged_power_data_wrapper_diagnostics'],
  'scope':NOTE_SCOPE+' Coefficient-formula membership is not native encoding or membership of geometric Valid. No Mathlib/scalar foundation removal, unrestricted completeness, primitive fixed-point uniqueness or additional whole source assertion is claimed.'}
 changes[R/RECONCILIATION]=dump(summary)
 need(len(changes)==48 and set(changes)=={V/'staged-drafts.json',R/RECONCILIATION,*(R/p for p in DOCS),*(R/p for p in linked)},'Unexpected finalizer write set')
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
