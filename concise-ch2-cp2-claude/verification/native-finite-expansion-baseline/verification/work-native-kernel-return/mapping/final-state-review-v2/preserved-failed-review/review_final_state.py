"""Independent read-only final155 review. Writes only its own review result."""
from pathlib import Path
from copy import deepcopy
from collections import Counter
import argparse,hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-native-kernel-return'
D=Path(__file__).resolve().parent;M=Q/'mapping/workflow';B=R/'verification/native-kernel-return-baseline';V=R/'verification'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--main-report-sha256',required=True);REPORT_SHA=parser.parse_args().main_report_sha256
assert re.fullmatch('[0-9a-f]{64}',REPORT_SHA)
# Final exact application/workflow review pins will be supplied before independent static review.
REVIEW_INPUTS_SHA='6f3ab34a50074e5674ade02ae63f70cae866acdd475db0161416417c06836ca3'
assert REVIEW_INPUTS_SHA is not None,'Reviewer not yet sealed against final reviewed workflow/application'
assert sha(D/'reviewer-inputs.json')==REVIEW_INPUTS_SHA
review_inputs=read(D/'reviewer-inputs.json');assert review_inputs['ready'] is True
for rel,h in review_inputs['files'].items():assert sha(R/rel)==h,rel
STANDARD={'Classical.choice','Quot.sound','propext'}
NAMES=['NativeEqualityCore', 'NativeEqualitySemantics', 'NativeEqualityProblemCore', 'NativeEqualityProblemSemantics', 'NativeKernelReturnCore', 'NativeKernelReturnMeaning', 'NativeKernelReturnProblemCore', 'NativeKernelReturnProblemMeaning', 'NativeFrameKernelCore', 'NativeFrameKernelMeaning', 'NativeEqualityCodecs', 'NativeEqualityProblemInterpretation', 'NativeEqualityProblemMembership', 'NativeKernelReturnMembership', 'NativeFrameKernelMembership']
NEW_MODULES={'Concise.'+x for x in NAMES};NEW_SOURCES={'Concise/'+x+'.lean' for x in NAMES}
CORE_MODULES={'Concise.NativeEqualityCodecs', 'Concise.NativeKernelReturnProblemCore', 'Concise.NativeEqualityProblemCore', 'Concise.NativeEqualityCore', 'Concise.NativeFrameKernelCore', 'Concise.NativeKernelReturnCore'}
EXCEPTIONS=set()
canonical=R/'verification/native-kernel-return-canonical-checkpoint'
preserve=R/'verification/native-kernel-return-preservation-checkpoint'
DIAGNOSTICS={n for n,r in read(canonical/'route-specs.json').items() if r['diagnostic_only']}
EXPECTED_CONTEXT={n:set(r['diagnostic_expected_present']) for n,r in read(canonical/'local-all-owned-route-gates.json').items()}
assert sha(B/'manifest.json')=='e9b2c05580ca716eae664c28e3cb187a10019b2634c39fdc3eee68ec28a956ff'
baseline=read(B/'manifest.json');assert len(baseline['files'])==415
for rel,h in baseline['files'].items():assert sha(B/rel)==h,rel
report_path=V/'concise-audit.json';assert sha(report_path)==REPORT_SHA
report=read(report_path);assert report['status']=='passed' and report['root']==str(R)
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(current)==155 and current==report['source_sha256']
assert set(current)-baseline['source_sha256'].keys()==NEW_SOURCES and not baseline['source_sha256'].keys()-current.keys()
assert {p for p,h in baseline['source_sha256'].items() if current[p]!=h}=={'Concise.lean'}
assert report['theorem_count']==len(report['theorems'])==3673
assert set(report['axiom_union'])==STANDARD and report['import_report']['zfc_modules']==[]
assert report['core_theorem_count']==538 and report['core_axiom_union']==[]
rec_path=V/'integration-native-kernel-return-reconciliation.json';fresh_path=V/'integration-native-kernel-return-final-freshness.json'
rec,fresh=read(rec_path),read(fresh_path)
assert rec['status']==fresh['status']=='passed' and rec['goal_status']==fresh['goal_status']=='active'
assert rec['report_sha256']==fresh['main_report_sha256']==REPORT_SHA and fresh['reconciliation_sha256']==sha(rec_path)
assert rec['source_sha256']==current
application=read(Q/'application-result.json');approved=read(Q/'application-review.json');inputs=read(Q/'application-inputs.json')
assert approved['status']=='passed' and approved['unresolved']==[] and inputs['ready'] and not inputs['pending']
assert approved['application_inputs_sha256']==sha(Q/'application-inputs.json')==application['application_inputs_sha256']
assert approved['application_script_sha256']==sha(Q/'apply_candidate.py')==application['application_script_sha256']
assert approved['changes']==application['changes'] and len(application['changes'])==35
assert current==application['source_sha256'] and application['old_main_report_sha256']==baseline['main_report_sha256']
main_run=read(Q/'main-audit/result.json');assert main_run['status']=='passed' and main_run['exit_code']==0 and main_run['source_hashes_unchanged']
assert main_run['application_sha256']==sha(Q/'application-result.json') and main_run['main_report_sha256']==REPORT_SHA and main_run['checker_sha256']==application['checker_sha256']
assert (application['source_count'],application['new_modules'],application['replaced_module_sources'],application['changed_old_proof_bodies'],application['stages'])==(155,15,0,0,141)
assert sha(R/'scripts/check_concise.py')==report['audit_script_sha256']==inputs['checker_candidate']['sha256']==application['checker_sha256']
assert sha(R/'scripts/check_foundation_core.py')==inputs['foundation_checker_candidate']['sha256']==application['foundation_checker_sha256']
assert report['audit_helpers_sha256']==read(B/'verification/concise-audit.json')['audit_helpers_sha256']
for p,h in report['audit_helpers_sha256'].items():assert sha(R/p)==h
counts={'source_files':155,'public_theorems':3673,'owned_declarations':5926,'owned_theorems':4014,'new_native_owned_declarations':407,'core_theorems':538,'foundation_declarations':1407,'foundation_theorems':471,'foundation_modules':24,'certificate_routes':122,'construction_routes':428,'native_kernel_return_routes':35,'native_kernel_return_diagnostics':32,'native_kernel_return_all_owned_routes':409,'native_kernel_return_shared_owned_routes':2,'selected_route_records':1032,'native_kernel_return_all_owned_contexts':40}
for k,n in counts.items():assert rec[k]==fresh[k]==n,(k,rec[k],fresh[k])
assert rec['preserved_old_owned_declarations']==5519
assert rec['new_whole_source_assertions']==0 and rec['new_internal_kernel_return_problem_schemas']==2 and rec['preserved_internal_unique_pair_problem_schemas']==1
assert rec['preserved_internal_geometric_formula_schemas']==1 and rec['execution_faces']==[False,True]
for k in ['old_mathematical_source_changes','old_proof_body_changes','old_ownership_transfers','old_renames_or_retirements','old_stages_with_new_proof_successor']:assert rec[k]==[]
assert rec['old_manifests_with_new_proof_successor']=={}
assert (rec['staged_total'],rec['staged_integrated'],rec['pending_staged'],rec['main_linked_manifests'],rec['ledger_whole'],rec['ledger_components'],rec['checked_corrections'])==(141,141,0,44,35,136,3)
assert (fresh['staged_records'],fresh['staged_integrated'],fresh['pending_staged'],fresh['main_linked_manifests'],fresh['source_whole'],fresh['source_components'],fresh['separate_corrections'])==(141,141,0,44,35,136,3)
assert fresh['exact_replayed_metadata_files']==51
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
assert sorted(metadata)==['Drk/.DS_Store','Drk/Papers/.DS_Store','papers/.DS_Store','papers/no-free-parameters/.DS_Store','papers/no-free-parameters/notes/.DS_Store','papers/no-free-parameters/notes/2026-15-27-selection-explained/.DS_Store','papers/particles-compact-dual/.DS_Store']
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
assert len(actual_tops)==44 and actual_tops.keys()==set(baseline['manifest_current_links'])|{'verification/integration-native-kernel-return.json'}
assert set(rec['linked_manifests'])==actual_tops.keys()
for rel in baseline['manifest_current_links']:
 old=read(B/rel);new=actual_tops[rel];link=new['main_integration_audit'];oldlink=old['main_integration_audit']
 assert link['report']=='verification/concise-audit.json' and link['report_sha256']==REPORT_SHA
 assert link['source_sha256']==oldlink['source_sha256'] and all(current[p]==h for p,h in link['source_sha256'].items())
 restored=deepcopy(new);restored['main_integration_audit']=oldlink
 assert restored.pop('pre_native_kernel_return_manifest')=={'path':str((B/rel).relative_to(R)),'sha256':sha(B/rel)}
 checkpoint=restored.pop('native_kernel_return_checkpoint');assert checkpoint['report']=='verification/concise-audit.json' and checkpoint['report_sha256']==REPORT_SHA
 history=restored.pop('historical_main_integration_audits');assert history==old.get('historical_main_integration_audits',[])+[oldlink]
 if 'historical_main_integration_audits' in old:restored['historical_main_integration_audits']=old['historical_main_integration_audits']
 assert restored==old,rel
newtop=deepcopy(actual_tops['verification/integration-native-kernel-return.json']);original_top=read(R/inputs['top_manifest']['source']);link=newtop.pop('main_integration_audit')
assert sha(R/inputs['top_manifest']['source'])==inputs['top_manifest']['sha256']
assert link['source_sha256']==original_top['source_sha256']=={p:current[p] for p in NEW_SOURCES}
assert link['report_sha256']==REPORT_SHA
assert newtop.pop('historical_direct_check_status')==original_top['status'];newtop['status']=original_top['status'];assert newtop==original_top
stages=read(V/'staged-drafts.json');oldstages=read(B/'verification/staged-drafts.json');oldby={s['path']:s for s in oldstages};newby={s['path']:s for s in stages}
assert len(newby)==len(stages)==141 and len(oldby)==126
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
rawrows=read(V/'concise-dependencies-raw.json');rows={x['name']:x for x in rawrows};assert len(rows)==len(rawrows)==12569
owned={n:r for n,r in rows.items() if r['module']=='Concise' or r['module'].startswith('Concise.')};assert len(owned)==5926 and sum(r['kind']=='theorem' for r in owned.values())==4014
assert all(r['axioms_audited'] and set(r['axioms'])<=STANDARD for r in owned.values())
newowned={n:r for n,r in owned.items() if r['module'] in NEW_MODULES};assert len(newowned)==407
native_core={n:r for n,r in newowned.items() if r['module'] in CORE_MODULES};assert len(native_core)==192 and all(r['axioms']==[] for r in native_core.values())
assert sum(r['kind']=='theorem' for r in native_core.values())==41
# Fresh standalone foundation report covers old18 plus exact6 new core modules.
foundation_path=V/'foundation-core-audit.json';foundation=read(foundation_path);oldfoundation=read(B/'verification/foundation-core-audit.json')
assert sha(foundation_path)==rec['foundation_report_sha256']==fresh['foundation_report_sha256']==pins['foundation_report_sha256']
assert sha(foundation_path)!=baseline['foundation_report_sha256'] and foundation['status']=='passed' and foundation['axiom_union']==[]
foundation_run=read(Q/'foundation-audit/result.json');assert foundation_run['status']=='passed' and foundation_run['exit_code']==0 and foundation_run['source_hashes_unchanged']
assert foundation_run['application_sha256']==sha(Q/'application-result.json') and foundation_run['foundation_report_sha256']==sha(foundation_path) and foundation_run['foundation_checker_sha256']==application['foundation_checker_sha256']
assert set(foundation['source_sha256'])==set(oldfoundation['source_sha256'])|{n.replace('.','/')+'.lean' for n in CORE_MODULES}
assert all(current[p]==h for p,h in foundation['source_sha256'].items())
fm={p[:-5].replace('/','.') for p in foundation['source_sha256']};assert len(fm)==24
fc={m:{'declarations':sum(r['module']==m for r in owned.values()),'theorems':sum(r['module']==m and r['kind']=='theorem' for r in owned.values())} for m in fm}
assert foundation['module_counts']==fc and foundation['declaration_count']==sum(v['declarations'] for v in fc.values())==1407
assert foundation['theorem_count']==sum(v['theorems'] for v in fc.values())==471
assert all(r['axioms']==[] for r in owned.values() if r['module'] in fm)
# Independent full local TYPE/BODY traversal, without checker/workflow imports.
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
local=read(canonical/'local-references-raw.json');assert len(local)==12569
for previous in local:
 row=rows[previous['name']]
 for k,v in previous.items():assert (sorted(row[k])==sorted(v) if k.endswith('_references') else row[k]==v),(previous['name'],k)
focused=read(canonical/'owned-axioms.json')['rows'];shared=read(canonical/'shared-owned-axioms.json')['rows']
shared_names={'Concise.NativeGeometrySemantics.ContextHolds.eq_1','Concise.NativeIdealSemantics.EqHolds.eq_1'}
assert len(focused)==407 and {r['name'] for r in focused}==set(newowned)
assert len(shared)==2 and {r['name'] for r in shared}==shared_names and not shared_names&set(newowned)
for item in focused+shared:
 row=rows[item['name']];assert row['module']==item['module'] and row['kind']==item['kind']
 assert sorted(row['axioms'])==sorted(item['builtin_axioms'])==sorted(item['memoized_axioms'])
for n in shared_names:assert rows[n]['module']=='Concise.NativeCompanionMeaning'
specs=read(canonical/'route-specs.json');allg=read(canonical/'local-all-owned-route-gates.json')
fixed=set(read(canonical/'fixed-supplier-inventory.json'))
assert len(specs)==67 and len(allg)==409 and set(allg)==set(newowned)|shared_names
native=report['native_kernel_return_audit'];assert native['owned_declaration_count']==407
assert native['route_count']==len(native['routes'])==35 and native['diagnostic_route_count']==len(native['diagnostics'])==32
assert set(native['diagnostics'])==DIAGNOSTICS and rec['native_kernel_return_context_diagnostics']==native['diagnostics']
assert native['all_owned_route_count']==len(native['all_owned_routes'])==409 and set(native['all_owned_routes'])==set(allg)
assert native['shared_owned_gate_count']==2
for root,g in allg.items():
 reached=closure(root);actual=native['all_owned_routes'][root]
 expected=set(g['diagnostic_expected_present']);expectedfixed=set(g.get('fixed_suppliers_expected_present',[]))
 assert set(g['forbidden'])&reached==expected|expectedfixed
 assert fixed&reached==expectedfixed
 assert not any(n.startswith(p) for p in g['forbidden_prefixes'] for n in reached)
 assert not any(n.startswith(p) for p in g.get('forbidden_prefixes_without_local_vertices',[]) for n in rows)
 assert set(actual['diagnostic_suppliers_reached'])==expected and set(actual['fixed_suppliers_reached'])==expectedfixed
 expanded=(set(g['forbidden']) & rows.keys()) | {n for n in rows if any(n.startswith(p) for p in g['forbidden_prefixes'])}
 assert actual['forbidden_absent']==sorted(expanded-expected-expectedfixed)
 assert len(reached)==actual['local_dependency_count'] and actual['module']==rows[root]['module'] and actual['kind']==rows[root]['kind']
 if g.get('fixed_certificate_independence'):assert not expectedfixed and fixed<=set(g['forbidden'])
assert sum(bool(r['diagnostic_suppliers_reached']) for r in native['all_owned_routes'].values())==40
for root,spec in specs.items():
 reached=closure(root);expected=set(spec['diagnostic_expected_present']);monitoredfixed=set(spec.get('fixed_suppliers_expected_present',[]))
 assert set(spec['required'])<=reached and set(spec['direct_body'])<=set(rows[root]['body_references'])
 assert set(spec['forbidden'])&reached==expected|monitoredfixed
 assert not any(n.startswith(p) for p in spec['forbidden_prefixes'] for n in reached)
 assert not any(n.startswith(p) for p in spec.get('forbidden_prefixes_without_local_vertices',[]) for n in rows)
 actual=(native['diagnostics'] if spec['diagnostic_only'] else native['routes'])[root]
 assert actual['fixed_suppliers_reached']==sorted(fixed&reached)
 assert actual['fixed_suppliers_monitored_expected']==sorted(monitoredfixed)
 assert actual.get('diagnostic_suppliers_reached',[])==sorted(expected)
 if spec['fixed_certificate_independence']:assert not fixed&reached
route_records=[]
def scan_routes(value,path=()):
 if isinstance(value,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=value.keys():
   root=path[-1];assert root in rows,path;reached=closure(root)
   assert len(reached)==value['local_dependency_count']
   assert set(value['required_present'])<=reached and not(set(value['forbidden_absent'])&reached)
   for key,names in value.items():
    if key.startswith('direct_body_') and key.endswith('_present'):assert set(names)<=set(rows[root]['body_references'])
   assert not any(n.startswith(p) for p in value.get('forbidden_prefixes',[]) for n in reached)
   route_records.append({'path':list(path),'root':root})
  for k,v in value.items():scan_routes(v,path+(k,))
 elif isinstance(value,list):
  for i,v in enumerate(value):scan_routes(v,path+(i,))
scan_routes(report);assert len(route_records)==1032
# Replay exactly the257 additive old-prefix fields, keeping all930 original rows frozen.
delta_path=pinned(contract['old_prefix_expansion_contract']);delta=read(delta_path)
assert sha(delta_path)=='a68568143585d4ca6ceac1565d61faf6cf6664ea54f09a80242cfe83d90a9bdf'
assert delta['baseline_report_sha256']==baseline['main_report_sha256'] and delta['canonical_graph_sha256']==sha(canonical/'local-references-raw.json')
added={'Concise.NativeCompanionCore.first.eq_1','Concise.NativeCompanionCore.second.eq_1'}
assert set(delta['automatic_new_exclusions'])==added and delta['changed_old_report_fields']==len(delta['deltas'])==257
assert delta['all_other_old_fields_exact_after_global_census_maintenance'] and delta['old_dependency_count_changes']==delta['old_exclusions_removed']==[] and delta['checker_logic_unchanged']
for n in added:assert n in newowned and rows[n]['module']=='Concise.NativeFrameKernelMeaning' and rows[n]['axioms']==[]
oldreport=read(B/'verification/concise-audit.json');expanded=deepcopy(oldreport);seenpaths=set();groups=Counter()
for d in delta['deltas']:
 path=d['path'];assert len(path)==4 and path[-1]=='forbidden_absent' and tuple(path) not in seenpaths
 seenpaths.add(tuple(path));groups[tuple(path[:2])]+=1
 assert set(d['added'])==added and d['removed']==[] and set(d['new'])==set(d['old'])|added
 target=expanded;actual=report
 for k in path[:-1]:target=target[k];actual=actual[k]
 assert target[path[-1]]==d['old'] and actual[path[-1]]==d['new'];target[path[-1]]=d['new']
assert groups=={('geometric_construction_audit','routes'):18,('native_datum_audit','routes'):18,('native_datum_audit','all_owned_routes'):221}
def route_map(value,path=(),out=None):
 if out is None:out={}
 if isinstance(value,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=value.keys():out[path]=value
  for k,v in value.items():route_map(v,path+(k,),out)
 elif isinstance(value,list):
  for i,v in enumerate(value):route_map(v,path+(i,),out)
 return out
oldroutes=route_map(oldreport);expectedroutes=route_map(expanded);newroutes=route_map(report)
assert len(oldroutes)==930 and len(newroutes)==1032 and set(oldroutes)==set(expectedroutes)
for path,value in expectedroutes.items():assert newroutes[path]==value,path
assert expanded['native_datum_audit']['all_owned_routes']==report['native_datum_audit']['all_owned_routes']
assert len(report['native_datum_audit']['all_owned_routes'])==327
assert rec['old_selected_route_records_preserved_in_baseline']==930 and rec['old_expanded_exclusion_fields_strengthened']==fresh['old_expanded_exclusion_fields_strengthened']==257
assert rec['old_prefix_expansion_contract']==fresh['old_prefix_expansion_contract']==contract['old_prefix_expansion_contract']
# Preserve all old owners exactly; classify the two prototype duplicates without inventing new owners.
oldraw=read(B/'verification/concise-dependencies-raw.json');oldrows={r['name']:r for r in oldraw};assert len(oldrows)==12162
assert not oldrows.keys()-rows.keys() and rows.keys()-oldrows.keys()==newowned.keys()
for n,old in oldrows.items():
 new=rows[n]
 for k in ['module','kind','body_available','axioms_audited']:assert old[k]==new[k]
 for k in ['axioms','type_references','body_references']:assert sorted(old[k])==sorted(new[k]),(n,k)
rawpres=read(preserve/'old-main-comparison.json');assert rawpres['status']=='passed' and rawpres['variant_rows']==len(rawpres['rows'])==5519
assert {r['name'] for r in rawpres['rows']}==set(owned)-set(newowned)
for r in rawpres['rows']:
 assert r['old_name']==r['name'] and r['old_owner']==r['canonical_owner']==rows[r['name']]['module']
 assert all(r[k] for k in ['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed'])
aggregate=read(preserve/'preservation.json');assert aggregate['status']=='passed' and aggregate['classification']=='exact-shared-owner-classification'
assert aggregate['unique_new_owners']==407 and aggregate['shared_existing_old_owners']==2 and aggregate['prototype_variant_rows']==409
assert aggregate['new_body_exceptions']==[] and aggregate['type_or_body_equivalence_relaxations']==[]
assert aggregate['old_owned_raw_exact']==5519 and aggregate['old_local_graph_rows_exact']==12162
assert aggregate['all407_new_owner_relocations_exact'] and aggregate['shared2_raw_type_body_exact'] and aggregate['shared2_original_main_owner_preserved'] and aggregate['all409_axioms_equal_to_prototype']
proto=read(preserve/'prototype-comparison.json');assert proto['status']=='failed' and len(proto['rows'])==409
assert sha(preserve/'prototype-comparison.json')==aggregate['failed_prototype_comparison_sha256'] and aggregate['original_owner_predicate_attempt_preserved_failed']
assert {r['name'] for r in proto['rows']}==set(newowned)|shared_names
shared_contract=read(preserve/'shared-prototype-owner-contract.json');assert set(shared_contract)==shared_names
for r in proto['rows']:
 assert all(r[k] for k in ['raw_type_equal','private_rename_type_equal','private_rename_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal'])
 assert r['canonical_owner']==rows[r['name']]['module']
 if r['name'] in shared_names:
  assert r['raw_body_equal'] and not r['owner_matches_branch'] and not r['passed']
  sc=shared_contract[r['name']]
  assert sc['classification_passed'] and sc['existing_main_owner_preserved'] and not sc['actual_new_declaration'] and sc['fresh_builtin_memo_equal']
  assert sorted(sc['axioms'])==sorted(rows[r['name']]['axioms'])
 else:assert r['owner_matches_branch'] and r['passed']
# The root's pinned fail-stop runner must have completed every exact reviewed command.
sequence=read(Q/'mapping/workflow-command-sequence.json');run_final=read(Q/'finalization-run/result.json');launch=read(Q/'finalization-run/launch.json')
assert run_final['status']=='passed' and len(run_final['rows'])==len(sequence['steps'])==9
assert launch['runner_sha256']==sha(Q/'run_finalization.py') and launch['sequence_sha256']==sha(Q/'mapping/workflow-command-sequence.json')
assert launch['main_report_sha256']==REPORT_SHA and launch['foundation_report_sha256']==sha(foundation_path)
for i,(step,result) in enumerate(zip(sequence['steps'],run_final['rows'])):
 assert step['step']==result['step']==i+1 and result['command']==step['argv'] and result['exit_code']==0
 assert R/result['output']==Path(step['stdout_path']) and sha(R/result['output'])==result['output_sha256']
for rel,h in rec['documentation_sha256'].items():
 assert sha(R/rel)==h and '155' in (R/rel).read_text()
assert all(current[p]==sha(R/p) for p in current) and sha(report_path)==REPORT_SHA
output={'status':'passed-independent-final-state-review','unresolved':[],
 'scope':'Independent read-only final155 review: actual source/owner/AX census, fresh foundation, original snapshots,43 preserved top histories126 old stages,695 ledger semantics,407 new plus2 shared owners, exact257 additive old-prefix fields and all1032 selected records checked without importing workflow or checker functions.',
 'main_report_sha256':REPORT_SHA,**counts,'stages':141,'links':44,'old_owned_raw_exact':5519,'old_local_rows_exact':12162,
 'new_unique_owners':407,'shared_existing_old_owners':2,'prototype_variant_rows':409,'new_raw_body_exceptions':[],
 'source_coverage':{'whole':35,'components':136,'corrections':3},'ledger_metadata_changes':len(diffs),'ledger_changes_by_field':dict(Counter(x['field'] for x in diffs)),
 'ledger_semantic_structure_preserved':True,'original_snapshot_unchanged':raw['unchanged'],'original_nonmetadata_unchanged':nonmeta['unchanged'],'original_file_count':1830,'strict_nonmetadata_count':1823,'metadata_count':7,'metadata_changes':meta['changed'],'copied_drk_unchanged':copied_check['unchanged'],'copied_drk_count':461,
 'canonical_native_routes_rechecked':67,'all_new_and_shared_owned_gates_rechecked':409,'all_current_selected_route_records_rechecked':1032,
 'old_selected_records_preserved_in_baseline':930,'old_additive_exclusion_fields':257,'old_separate_native_datum_owner_gates':327,
 'goal_status':'active','reviewer_sha256':sha(Path(__file__)),'reviewer_inputs_sha256':REVIEW_INPUTS_SHA,
 'evidence_sha256':{str(p.relative_to(R)):sha(p) for p in [report_path,rec_path,fresh_path,ledger_path,V/'source-ledger-audit.json',foundation_path,Q/'main-audit/result.json',Q/'foundation-audit/result.json',M/'inputs.json',M/'independent-review.json',V/'concise-dependencies-raw.json',delta_path,Q/'finalization-run/result.json']},
 'main_files_written':False,'original_files_written':False}
out=D/'final-state-review.json';assert not out.exists();out.write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps({'status':output['status'],'review_sha256':sha(out),'ledger_metadata_changes':len(diffs),'original_snapshot_unchanged':raw['unchanged']},indent=2))
