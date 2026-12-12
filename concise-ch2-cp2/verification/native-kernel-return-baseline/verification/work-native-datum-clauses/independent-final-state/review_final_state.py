"""Independent read-only final140 review. Writes only its own review result."""
from pathlib import Path
from copy import deepcopy
from collections import Counter
import argparse,hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-native-datum-clauses'
D=Path(__file__).resolve().parent;M=Q/'mapping/workflow';B=R/'verification/native-datum-clauses-baseline';V=R/'verification'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--main-report-sha256',required=True);REPORT_SHA=parser.parse_args().main_report_sha256
assert re.fullmatch('[0-9a-f]{64}',REPORT_SHA)
# Final exact application/workflow review pins will be supplied before independent static review.
REVIEW_INPUTS_SHA='73e90fc5e147631101bce8bf952290f91e38343e2bb638b1a607bcf9c9dab4df'
assert REVIEW_INPUTS_SHA is not None,'Reviewer not yet sealed against final reviewed workflow/application'
assert sha(D/'reviewer-inputs.json')==REVIEW_INPUTS_SHA
review_inputs=read(D/'reviewer-inputs.json');assert review_inputs['ready'] is True
for rel,h in review_inputs['files'].items():assert sha(R/rel)==h,rel
STANDARD={'Classical.choice','Quot.sound','propext'}
NAMES=['NativeIdealCore','NativeIdealSemantics','NativeUniquePairCore','NativeUniquePairSemantics','NativeUniquePairCodecs','NativeCompanionCore','NativeCompanionMeaning','NativeUniquePairInterpretation','NativeUniquePairMembership','NativeCompanionMembership']
NEW_MODULES={'Concise.'+x for x in NAMES};NEW_SOURCES={'Concise/'+x+'.lean' for x in NAMES}
CORE_MODULES={'Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore'}
EXCEPTIONS=set()
canonical=R/'verification/native-datum-clauses-canonical-checkpoint'
preserve=R/'verification/native-datum-clauses-preservation-checkpoint'
DIAGNOSTICS={n for n,r in read(canonical/'route-specs.json').items() if r['diagnostic_only']}
EXPECTED_CONTEXT={n:set(r['diagnostic_expected_present']) for n,r in read(canonical/'local-all-owned-route-gates.json').items()}
assert sha(B/'manifest.json')=='c0663b9d85185e63e8e54b6370d0847686ce908c0e2c88eae758a60a45f353ba'
baseline=read(B/'manifest.json');assert len(baseline['files'])==403
for rel,h in baseline['files'].items():assert sha(B/rel)==h,rel
report_path=V/'concise-audit.json';assert sha(report_path)==REPORT_SHA
report=read(report_path);assert report['status']=='passed' and report['root']==str(R)
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(current)==140 and current==report['source_sha256']
assert set(current)-baseline['source_sha256'].keys()==NEW_SOURCES and not baseline['source_sha256'].keys()-current.keys()
assert {p for p,h in baseline['source_sha256'].items() if current[p]!=h}=={'Concise.lean'}
assert report['theorem_count']==len(report['theorems'])==3480
assert set(report['axiom_union'])==STANDARD and report['import_report']['zfc_modules']==[]
assert report['core_theorem_count']==497 and report['core_axiom_union']==[]
rec_path=V/'integration-native-datum-clauses-reconciliation.json';fresh_path=V/'integration-native-datum-clauses-final-freshness.json'
rec,fresh=read(rec_path),read(fresh_path)
assert rec['status']==fresh['status']=='passed' and rec['goal_status']==fresh['goal_status']=='active'
assert rec['report_sha256']==fresh['main_report_sha256']==REPORT_SHA and fresh['reconciliation_sha256']==sha(rec_path)
assert rec['source_sha256']==current
application=read(Q/'application-result.json');approved=read(Q/'application-review.json');inputs=read(Q/'application-inputs.json')
assert approved['status']=='passed' and approved['unresolved']==[] and inputs['ready'] and not inputs['pending']
assert approved['application_inputs_sha256']==sha(Q/'application-inputs.json')==application['application_inputs_sha256']
assert approved['application_script_sha256']==sha(Q/'apply_candidate.py')==application['application_script_sha256']
assert approved['changes']==application['changes'] and len(application['changes'])==25
assert current==application['source_sha256'] and application['old_main_report_sha256']==baseline['main_report_sha256']
main_run=read(Q/'main-audit/result.json');assert main_run['status']=='passed' and main_run['exit_code']==0 and main_run['source_hashes_unchanged']
assert main_run['application_sha256']==sha(Q/'application-result.json') and main_run['main_report_sha256']==REPORT_SHA and main_run['checker_sha256']==application['checker_sha256']
assert (application['source_count'],application['new_modules'],application['replaced_module_sources'],application['changed_old_proof_bodies'],application['stages'])==(140,10,0,0,126)
assert sha(R/'scripts/check_concise.py')==report['audit_script_sha256']==inputs['checker_candidate']['sha256']==application['checker_sha256']
assert sha(R/'scripts/check_foundation_core.py')==inputs['foundation_checker_candidate']['sha256']==application['foundation_checker_sha256']
assert report['audit_helpers_sha256']==read(B/'verification/concise-audit.json')['audit_helpers_sha256']
for p,h in report['audit_helpers_sha256'].items():assert sha(R/p)==h
counts={'source_files':140,'public_theorems':3480,'owned_declarations':5519,'owned_theorems':3790,'new_native_owned_declarations':327,'core_theorems':497,'foundation_declarations':1215,'foundation_theorems':430,'foundation_modules':18,'certificate_routes':122,'construction_routes':393,'native_unique_pair_routes':47,'native_unique_pair_diagnostics':17,'native_unique_pair_all_owned_routes':327,'native_unique_pair_all_owned_contexts':19}
for k,n in counts.items():assert rec[k]==fresh[k]==n,(k,rec[k],fresh[k])
assert rec['preserved_old_owned_declarations']==5192
assert rec['new_whole_source_assertions']==0 and rec['new_internal_unique_pair_problem_schemas']==1
assert rec['preserved_internal_geometric_formula_schemas']==1 and rec['execution_faces']==[False,True]
for k in ['old_mathematical_source_changes','old_proof_body_changes','old_ownership_transfers','old_renames_or_retirements','old_stages_with_new_proof_successor']:assert rec[k]==[]
assert rec['old_manifests_with_new_proof_successor']=={}
assert (rec['staged_total'],rec['staged_integrated'],rec['pending_staged'],rec['main_linked_manifests'],rec['ledger_whole'],rec['ledger_components'],rec['checked_corrections'])==(126,126,0,43,35,136,3)
assert (fresh['staged_records'],fresh['staged_integrated'],fresh['pending_staged'],fresh['main_linked_manifests'],fresh['source_whole'],fresh['source_components'],fresh['separate_corrections'])==(126,126,0,43,35,136,3)
assert fresh['exact_replayed_metadata_files']==50
pins=read(M/'inputs.json');assert pins['ready'] and not pins['pending']
assert rec['input_pins_sha256']==fresh['input_pins_sha256']==sha(M/'inputs.json') and pins['main_report_sha256']==REPORT_SHA
workflow=read(M/'independent-review.json');assert workflow['status']=='passed' and workflow['unresolved']==[]
assert workflow['workflow_contract_sha256']==sha(M/'workflow-contract.json')==pins['workflow_contract_sha256']
assert rec['helper_sha256']==workflow['reviewed_helpers']
assert set(workflow['reviewed_helpers'])=={'common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py'}
for p,h in workflow['reviewed_helpers'].items():assert sha(M/p)==h
for p,h in pins['immutable_files'].items():assert sha(R/p)==h,p
contract=read(M/'workflow-contract.json');assert contract['ready'] and contract['pending']==[]
def pinned(spec):
 p=R/spec['path'];assert p.resolve().is_relative_to(R.resolve()) and not p.is_symlink() and sha(p)==spec['sha256'];return p
def check_package(spec):
 p=pinned(spec);m=read(p)
 for rel,h in m['files'].items():
  f=p.parent/rel;assert f.resolve().is_relative_to(p.parent.resolve()) and not f.is_symlink() and sha(f)==h
 return p.parent,m
for spec in contract['package_manifests']:check_package(spec)
assert contract['application_inputs_sha256']==sha(Q/'application-inputs.json') and contract['application_review_sha256']==sha(Q/'application-review.json')
assert pinned(contract['application_result'])==Q/'application-result.json'
assert current==read(pinned(contract['source_cohort']))['sources']
# Independently remeasure original files, including the existing metadata-only drift.
snapshot_path=R/'provenance/source-snapshot.json';assert sha(snapshot_path)=='ffa192908278f143ebfcf524a26bc8a89fa5c6a505dd9c3db7f472734b52512c'
snapshot=read(snapshot_path);expected=snapshot['files'];assert len(expected)==1830
metadata={p:h for p,h in expected.items() if Path(p).name=='.DS_Store'}
nonmetadata={p:h for p,h in expected.items() if Path(p).name!='.DS_Store'}
assert len(metadata)==7 and len(nonmetadata)==1823
assert sorted(metadata)==['Drk/.DS_Store','Drk/Papers/.DS_Store','papers/.DS_Store','papers/no-free-parameters/.DS_Store','papers/no-free-parameters/notes/.DS_Store','papers/no-free-parameters/notes/2026-10-27-selection-explained/.DS_Store','papers/particles-compact-dual/.DS_Store']
def compare(root,expected):
 changed=[];missing=[];symlinks=[]
 for rel,digest in expected.items():
  p=root/rel
  if not p.is_file():missing.append(rel)
  elif p.is_symlink():symlinks.append(rel)
  elif sha(p)!=digest:changed.append(rel)
 return {'files_checked':len(expected),'changed':changed,'missing':missing,'symlinks':symlinks,'unchanged':not(changed or missing or symlinks)}
original=Path(snapshot['source']);assert original.resolve()!=R.resolve()
raw=compare(original,expected);nonmeta=compare(original,nonmetadata);meta=compare(original,metadata)
assert nonmeta['unchanged']
assert raw==report['original_snapshot']==rec['original_snapshot']==fresh['original_snapshot']
for r in [report,rec,fresh]:
 c=r['original_snapshot_classification'];assert c['non_metadata']==nonmeta and c['metadata']==meta and c['metadata_paths']==sorted(metadata)
for r in [rec,fresh]:assert r['original_snapshot_unchanged']==raw['unchanged'] and r['original_nonmetadata_unchanged'] is True and r['original_metadata_changes']==meta['changed']
copied={p:h for p,h in expected.items() if p=='Drk.lean' or p.startswith('Drk/')};assert len(copied)==461
copied_check=compare(R,copied);assert copied_check['unchanged'] and copied_check==report['copied_drk_snapshot'] and rec['copied_Drk_unchanged'] and fresh['copied_Drk_unchanged']
# Old integration records retain their complete historical claims and source scopes.
actual_tops={str(p.relative_to(R)):read(p) for p in V.glob('integration-*.json') if isinstance(read(p),dict) and 'main_integration_audit' in read(p)}
assert len(actual_tops)==43 and actual_tops.keys()==set(baseline['manifest_current_links'])|{'verification/integration-native-datum-clauses.json'}
assert set(rec['linked_manifests'])==actual_tops.keys()
for rel in baseline['manifest_current_links']:
 old=read(B/rel);new=actual_tops[rel];link=new['main_integration_audit'];oldlink=old['main_integration_audit']
 assert link['report']=='verification/concise-audit.json' and link['report_sha256']==REPORT_SHA
 assert link['source_sha256']==oldlink['source_sha256'] and all(current[p]==h for p,h in link['source_sha256'].items())
 restored=deepcopy(new);restored['main_integration_audit']=oldlink
 assert restored.pop('pre_native_datum_clauses_manifest')=={'path':str((B/rel).relative_to(R)),'sha256':sha(B/rel)}
 checkpoint=restored.pop('native_datum_clauses_checkpoint');assert checkpoint['report']=='verification/concise-audit.json' and checkpoint['report_sha256']==REPORT_SHA
 history=restored.pop('historical_main_integration_audits');assert history==old.get('historical_main_integration_audits',[])+[oldlink]
 if 'historical_main_integration_audits' in old:restored['historical_main_integration_audits']=old['historical_main_integration_audits']
 assert restored==old,rel
newtop=deepcopy(actual_tops['verification/integration-native-datum-clauses.json']);original_top=read(R/inputs['top_manifest']['source']);link=newtop.pop('main_integration_audit')
assert sha(R/inputs['top_manifest']['source'])==inputs['top_manifest']['sha256']
assert link['source_sha256']==original_top['source_sha256']=={p:current[p] for p in NEW_SOURCES}
assert link['report_sha256']==REPORT_SHA
assert newtop.pop('historical_direct_check_status')==original_top['status'];newtop['status']=original_top['status'];assert newtop==original_top
stages=read(V/'staged-drafts.json');oldstages=read(B/'verification/staged-drafts.json');oldby={s['path']:s for s in oldstages};newby={s['path']:s for s in stages}
assert len(newby)==len(stages)==126 and len(oldby)==116
assert newby.keys()-oldby.keys()==pins['pending_stages'].keys()==contract['new_stage_targets'].keys()
prestage={s['path']:s for s in read(M/'pre-finalization-staged-drafts.json')};assert sha(M/'pre-finalization-staged-drafts.json')==pins['pre_finalization_stages_sha256']
for name,s in newby.items():
 assert sha(R/name)==s['sha256'];link=s['integrated_successor'];assert link['source_sha256']==current[link['path']] and link['report_sha256']==REPORT_SHA
 if name in oldby:
  old=oldby[name];assert old['integrated_successor']['path']==link['path'] and old['integrated_successor']['source_sha256']==link['source_sha256']
  restored=deepcopy(s);restored['integrated_successor']=old['integrated_successor']
  oldextras=old.get('additional_integrated_successors',[]);newextras=restored.get('additional_integrated_successors',[]);assert len(oldextras)==len(newextras)
  for oldextra,newextra in zip(oldextras,newextras):
   assert newextra['source_sha256']==current[newextra['path']]
   if 'report' in newextra:assert newextra['report_sha256']==REPORT_SHA;newextra['report_sha256']=oldextra['report_sha256']
  assert restored==old,name
 else:
  assert s['status']=='historical-checked-draft-with-integrated-successor' and s['historical_check_status']=='checked-staging-only-main-integration-pending'
  assert link['path']==pins['pending_stages'][name]==contract['new_stage_targets'][name]
  restored=deepcopy(s);restored.pop('integrated_successor');restored['status']=restored.pop('historical_check_status');restored['scope']=restored.pop('historical_scope');assert restored==prestage[name]
# Direct ledger walk permits only refreshes of existing report/timestamp evidence.
ledger_path=R/'provenance/compact-dual-source-ledger.json';ledger=read(ledger_path);oldledger=read(B/'provenance/compact-dual-source-ledger.json')
source_report=read(V/'source-ledger-audit.json');assert source_report['status']=='passed' and source_report['ledger_sha256']==sha(ledger_path) and source_report['concise_audit_sha256']==REPORT_SHA
assert rec['source_ledger_report_sha256']==fresh['source_ledger_report_sha256']==sha(V/'source-ledger-audit.json')
assert (source_report['whole_assertions_proved'],source_report['checked_component_records'],source_report['checked_correction_records'])==(35,136,3)
diffs=[]
def walk(a,b,path=()):
 if isinstance(a,dict):
  assert isinstance(b,dict) and a.keys()==b.keys(),path
  for k in a:
   if a[k]==b[k]:continue
   if k=='verification_report_sha256':assert b[k]==REPORT_SHA;diffs.append({'path':list(path+(k,)),'field':k})
   elif k=='verification_audit_started_utc':assert b[k]==report['time_utc'];diffs.append({'path':list(path+(k,)),'field':k})
   else:walk(a[k],b[k],path+(k,))
 elif isinstance(a,list):
  assert isinstance(b,list) and len(a)==len(b),path
  for i,(x,y) in enumerate(zip(a,b)):walk(x,y,path+(i,))
 else:assert a==b,path
walk(oldledger,ledger)
assert len(ledger['environments'])==305 and len(ledger['unnumbered_assertions'])==390
rawrows=read(V/'concise-dependencies-raw.json');rows={x['name']:x for x in rawrows};assert len(rows)==len(rawrows)==12162
owned={n:r for n,r in rows.items() if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(owned)==5519 and sum(r['kind']=='theorem' for r in owned.values())==3790
assert all(r['axioms_audited'] and set(r['axioms'])<=STANDARD for r in owned.values())
newowned={n:r for n,r in owned.items() if r['module'] in NEW_MODULES};assert len(newowned)==327
native_core={n:r for n,r in newowned.items() if r['module'] in CORE_MODULES};assert len(native_core)==174 and all(r['axioms']==[] for r in native_core.values())
assert sum(r['kind']=='theorem' for r in native_core.values())==43
# Fresh standalone foundation report covers old14 plus exact4 new core modules.
foundation_path=V/'foundation-core-audit.json';foundation=read(foundation_path);oldfoundation=read(B/'verification/foundation-core-audit.json')
assert sha(foundation_path)==rec['foundation_report_sha256']==fresh['foundation_report_sha256']==pins['foundation_report_sha256']
assert sha(foundation_path)!=baseline['foundation_report_sha256'] and foundation['status']=='passed' and foundation['axiom_union']==[]
foundation_run=read(Q/'foundation-audit/result.json');assert foundation_run['status']=='passed' and foundation_run['exit_code']==0 and foundation_run['source_hashes_unchanged']
assert foundation_run['application_sha256']==sha(Q/'application-result.json') and foundation_run['foundation_report_sha256']==sha(foundation_path) and foundation_run['foundation_checker_sha256']==application['foundation_checker_sha256']
assert set(foundation['source_sha256'])==set(oldfoundation['source_sha256'])|{n.replace('.','/')+'.lean' for n in CORE_MODULES}
assert all(current[p]==h for p,h in foundation['source_sha256'].items())
fm={p[:-5].replace('/','.') for p in foundation['source_sha256']};assert len(fm)==18
fc={m:{'declarations':sum(r['module']==m for r in owned.values()),'theorems':sum(r['module']==m and r['kind']=='theorem' for r in owned.values())} for m in fm}
assert foundation['module_counts']==fc and foundation['declaration_count']==sum(v['declarations'] for v in fc.values())==1215
assert foundation['theorem_count']==sum(v['theorems'] for v in fc.values())==430
assert all(r['axioms']==[] for r in owned.values() if r['module'] in fm)
# Independent full local TYPE/BODY traversal, without executing checker functions.
cache={}
def closure(root):
 if root not in cache:
  seen=set();todo=[root]
  while todo:
   n=todo.pop()
   if n in seen:continue
   assert n in rows,n;seen.add(n);todo+=rows[n]['type_references']+rows[n]['body_references']
  cache[root]=seen
 return cache[root]
# Canonical and preservation package paths were pinned above.
assert sha(canonical/'manifest.json')=='9f3a65823775f8824cbf6a5c02ff57415a557352b07483d71a5b473eb2da960e'
assert sha(preserve/'manifest.json')=='cd39d486a9f75df941879041e9cfc31de1852f5f572c6d4c8dc350e9d80f8b34'
for area in [canonical,preserve]:
 for p,h in read(area/'manifest.json')['files'].items():assert sha(area/p)==h
local=read(canonical/'local-references-raw.json');assert len(local)==12162
for previous in local:
 row=rows[previous['name']]
 for k,v in previous.items():assert (sorted(row[k])==sorted(v) if k.endswith('_references') else row[k]==v),(previous['name'],k)
focused=read(canonical/'owned-axioms.json')['rows'];assert len(focused)==327 and {r['name'] for r in focused}==set(newowned)
for item in focused:
 row=rows[item['name']];assert row['module']==item['module'] and row['kind']==item['kind'] and sorted(row['axioms'])==sorted(item['builtin_axioms'])==sorted(item['memoized_axioms'])
specs=read(canonical/'route-specs.json');assert len(specs)==64
for root,spec in specs.items():
 reached=closure(root);assert set(spec['required'])<=reached and set(spec['direct_body'])<=set(rows[root]['body_references'])
 hits=set(spec['forbidden'])&reached
 assert hits==EXPECTED_CONTEXT[root]==set(spec['diagnostic_expected_present'])
 assert bool(spec['diagnostic_only'])==(root in DIAGNOSTICS)
 assert not any(any(n.startswith(p) for p in spec['forbidden_prefixes']) for n in reached)
for module,spec in read(canonical/'module-exclusions.json').items():
 for root,row in newowned.items():
  if row['module']!=module:continue
  reached=closure(root);assert not reached&set(spec['forbidden'])
  assert not any(any(n.startswith(p) for p in spec['forbidden_prefixes']) for n in reached)
route_records=[]
def scan_routes(value,path=()):
 if isinstance(value,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=value.keys():
   root=path[-1];assert root in rows,path;reached=closure(root)
   assert len(reached)==value['local_dependency_count']
   assert set(value['required_present'])<=reached and not(set(value['forbidden_absent'])&reached)
   for key,names in value.items():
    if key.startswith('direct_body_') and key.endswith('_present'):assert set(names)<=set(rows[root]['body_references'])
   assert not any(any(n.startswith(p) for p in value.get('forbidden_prefixes',[])) for n in reached)
   if 'diagnostic_suppliers_reached' in value and root in EXPECTED_CONTEXT:assert set(value['diagnostic_suppliers_reached'])==EXPECTED_CONTEXT[root]<=reached
   route_records.append({'path':list(path),'root':root})
  for k,v in value.items():scan_routes(v,path+(k,))
 elif isinstance(value,list):
  for i,v in enumerate(value):scan_routes(v,path+(i,))
scan_routes(report);assert len(route_records)==930,len(route_records)
native=report['native_datum_audit'];assert native['owned_declaration_count']==327 and native['route_count']==len(native['routes'])==47
assert native['diagnostic_route_count']==len(native['diagnostics'])==17 and set(native['diagnostics'])==DIAGNOSTICS
assert rec['native_unique_pair_context_diagnostics']==native['diagnostics']
allg=read(canonical/'local-all-owned-route-gates.json');assert set(allg)==set(newowned)
assert native['all_owned_route_count']==len(native['all_owned_routes'])==327
assert set(native['all_owned_routes'])==set(newowned)
for root,g in allg.items():
 reached=closure(root);actual=native['all_owned_routes'][root]
 assert set(g['forbidden'])&reached==EXPECTED_CONTEXT[root]
 assert not any(any(n.startswith(p) for p in g['forbidden_prefixes']) for n in reached)
 assert set(actual['diagnostic_suppliers_reached'])==EXPECTED_CONTEXT[root]
 assert len(reached)==actual['local_dependency_count'] and not set(actual['forbidden_absent'])&reached
assert sum(bool(r['diagnostic_suppliers_reached']) for r in native['all_owned_routes'].values())==19
# Every prior route record must retain its exact assertions and dependency count.
def route_map(value,path=(),out=None):
 if out is None:out={}
 if isinstance(value,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=value.keys():out[path]=value
  for k,v in value.items():route_map(v,path+(k,),out)
 elif isinstance(value,list):
  for i,v in enumerate(value):route_map(v,path+(i,),out)
 return out
old_route_map=route_map(read(B/'verification/concise-audit.json'));new_route_map=route_map(report)
assert len(old_route_map)==819 and len(new_route_map)==930
for path,value in old_route_map.items():assert new_route_map[path]==value,path
# Exact preservation of every old owner, local dependency and baseline axiom set.
oldraw=read(B/'verification/concise-dependencies-raw.json');oldrows={r['name']:r for r in oldraw};assert len(oldrows)==11835
assert not oldrows.keys()-rows.keys() and rows.keys()-oldrows.keys()==newowned.keys()
for n,old in oldrows.items():
 new=rows[n]
 for k in ['module','kind','body_available','axioms_audited']:assert old[k]==new[k]
 for k in ['axioms','type_references','body_references']:assert sorted(old[k])==sorted(new[k]),(n,k)
rawpres=read(preserve/'old-main-comparison.json');assert rawpres['status']=='passed' and rawpres['variant_rows']==len(rawpres['rows'])==5192
assert {r['name'] for r in rawpres['rows']}==set(owned)-set(newowned)
for r in rawpres['rows']:
 assert r['old_name']==r['name'] and r['old_owner']==r['canonical_owner']==rows[r['name']]['module']
 assert all(r[k] for k in ['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed'])
aggregate=read(preserve/'preservation.json');assert aggregate['status']=='passed-exact-prototype-to-canonical-preservation'
assert aggregate['new_unique_owners']==327 and aggregate['prototype_variant_rows']==len(aggregate['rows'])==327
assert aggregate['new_unique_exact_bodies_mod_private_prefix']==327 and aggregate['new_generated_body_exception_names']==[]
assert aggregate['new_generated_body_exception_variant_rows']==0 and aggregate['duplicate_public_generated_names']==0
assert aggregate['new_unique_raw_bodies_equal_in_all_variants']==321
for r in aggregate['rows']:
 assert r['raw_type_equal'] and r['private_rename_type_equal'] and r['private_rename_body_equal']
 assert r['universes_equal'] and r['kind_equal'] and r['metadata_and_recursor_rules_equal'] and r['owner_matches_branch'] and r['axioms_equal'] and r['passed']
 assert r['canonical_axioms']==sorted(rows[r['name']]['axioms'])
for rel,h in rec['documentation_sha256'].items():
 assert sha(R/rel)==h;text=(R/rel).read_text();assert '140' in text
assert all(current[p]==sha(R/p) for p in current) and sha(report_path)==REPORT_SHA
output={'status':'passed-independent-final-state-review','unresolved':[],'scope':'Independent read-only final140 review: all source hashes, actual compiled owner/AX census, fresh foundation report, snapshot files, old metadata histories, exact ledger change limits and full TYPE/BODY route closure checked directly, without calling workflow or main-checker functions.','main_report_sha256':REPORT_SHA,**counts,'stages':126,'links':43,'changed_old_stage_sources':0,'changed_old_top_sources':0,'old_owned_raw_exact':5192,'old_local_rows_exact':11835,'new_unique_body_exceptions':sorted(EXCEPTIONS),'prototype_variant_rows':327,'new_exact_mod_private_prefix':327,'body_equivalence_for_generated_exceptions_claimed':False,'source_coverage':{'whole':35,'components':136,'corrections':3},'ledger_metadata_changes':len(diffs),'ledger_changes_by_field':dict(Counter(x['field'] for x in diffs)),'ledger_semantic_structure_preserved':True,'original_snapshot_unchanged':raw['unchanged'],'original_nonmetadata_unchanged':nonmeta['unchanged'],'original_file_count':1830,'strict_nonmetadata_count':1823,'metadata_count':7,'metadata_changes':meta['changed'],'copied_drk_unchanged':copied_check['unchanged'],'copied_drk_count':461,'canonical_native_routes_rechecked':64,'all_new_owned_direction_gates_rechecked':327,'all_current_route_records_rechecked':930,'native_companion_context_diagnostics':sorted(DIAGNOSTICS),'goal_status':'active','reviewer_sha256':sha(Path(__file__)),'reviewer_inputs_sha256':REVIEW_INPUTS_SHA,'evidence_sha256':{str(p.relative_to(R)):sha(p) for p in [report_path,rec_path,fresh_path,ledger_path,V/'source-ledger-audit.json',foundation_path,Q/'main-audit/result.json',Q/'foundation-audit/result.json',M/'inputs.json',M/'independent-review.json',V/'concise-dependencies-raw.json']},'main_files_written':False,'original_files_written':False}
out=D/'final-state-review.json';assert not out.exists();out.write_text(json.dumps(output,indent=2)+'\n');print(json.dumps({'status':output['status'],'review_sha256':sha(out),'ledger_metadata_changes':len(diffs),'original_snapshot_unchanged':raw['unchanged']},indent=2))
