"""Read-only guards for prospective native defining-clause integration over frozen140."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json
from copy import deepcopy
from collections import Counter
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q=R/'verification/work-native-kernel-return';D=Path(__file__).resolve().parent
B=R/'verification/native-kernel-return-baseline';V=R/'verification'
REPORT='verification/concise-audit.json';LEDGER='provenance/compact-dual-source-ledger.json'
RECONCILIATION='verification/integration-native-kernel-return-reconciliation.json'
FRESHNESS='verification/integration-native-kernel-return-final-freshness.json'
NEW_TOP='verification/integration-native-kernel-return.json'
DOCS=['README.md','docs/foundations-audit.md','docs/concise-obligations.md','docs/compact-dual-source-ledger.md','docs/next-algebraic-mappings.md']
STANDARD={'Classical.choice','Quot.sound','propext'}
NAMES=['NativeEqualityCore', 'NativeEqualitySemantics', 'NativeEqualityProblemCore', 'NativeEqualityProblemSemantics', 'NativeKernelReturnCore', 'NativeKernelReturnMeaning', 'NativeKernelReturnProblemCore', 'NativeKernelReturnProblemMeaning', 'NativeFrameKernelCore', 'NativeFrameKernelMeaning', 'NativeEqualityCodecs', 'NativeEqualityProblemInterpretation', 'NativeEqualityProblemMembership', 'NativeKernelReturnMembership', 'NativeFrameKernelMembership']
NEW_MODULES={'Concise.'+n for n in NAMES};NEW_SOURCES={'Concise/'+n+'.lean' for n in NAMES}
CORE_MODULES={'Concise.NativeEqualityProblemCore', 'Concise.NativeEqualityCodecs', 'Concise.NativeKernelReturnProblemCore', 'Concise.NativeKernelReturnCore', 'Concise.NativeFrameKernelCore', 'Concise.NativeEqualityCore'}
CORE_SOURCES={n.replace('.','/')+'.lean' for n in CORE_MODULES}
CHANGED=set()
HELPERS={'common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py'}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
dump=lambda x:json.dumps(x,indent=2,ensure_ascii=False)+'\n'
now=lambda:datetime.now(timezone.utc).isoformat()
def need(ok,message):
 if not ok:raise ValueError(message)
def rooted(p):
 p=R/p;need(p.resolve().is_relative_to(R.resolve()) and not p.is_symlink(),'Unsafe separate-copy path: '+str(p));return p
def pin(record):
 need(isinstance(record,dict) and isinstance(record.get('sha256'),str),'Unsealed evidence record')
 p=rooted(record['path']);need(sha(p)==record['sha256'],'Pinned evidence changed: '+record['path']);return p
def package(record):
 p=pin(record);manifest=read(p)
 for rel,h in manifest['files'].items():
  target=p.parent/rel
  need(target.resolve().is_relative_to(p.parent.resolve()) and not target.is_symlink() and isinstance(h,str) and sha(target)==h,'Preserved package changed: '+str(target))
 return manifest
def review_guard(digest):
 p=D/'independent-review.json';need(sha(p)==digest,'Independent workflow review changed');r=read(p)
 need(r['status']=='passed' and r['unresolved']==[],'Workflow review unresolved')
 need(set(r['reviewed_helpers'])==HELPERS,'Incomplete helper review')
 for n,h in r['reviewed_helpers'].items():need(sha(D/n)==h,'Reviewed helper changed: '+n)
 need(r['workflow_contract_sha256']==sha(D/'workflow-contract.json'),'Workflow contract not approved by exact review')
 return {'path':str(p.relative_to(R)),'sha256':digest}
def load_snapshot_helper():
 p=R/'verification/work-calibration-bisector/mapping/metadata-aware/metadata_snapshot.py'
 need(sha(p)=='8f7fc7f827dc1505a050cdd272d8c0dea700742714635f79103a3b8e7ae3c478','Historical snapshot helper changed')
 spec=importlib.util.spec_from_file_location('native_snapshot_predecessor',p);m=importlib.util.module_from_spec(spec);exec(compile(p.read_text(),str(p),'exec'),m.__dict__);return m

def expected_fields(document,contracts,label):
 need(isinstance(contracts,list) and contracts,'Missing concrete '+label+' expectations')
 for c in contracts:
  value=document
  for key in c['path']:value=value[key]
  need(value==c['equals'],label+' evidence differs: '+str(c['path']))

def expanded_old_report(baseline,contract,by):
 record=contract['old_prefix_expansion_contract'];path=pin(record)
 need(record['sha256']=='a68568143585d4ca6ceac1565d61faf6cf6664ea54f09a80242cfe83d90a9bdf','Unreviewed old-prefix expansion delta')
 delta=read(path);names={'Concise.NativeCompanionCore.first.eq_1','Concise.NativeCompanionCore.second.eq_1'}
 need(delta['status']=='passed-exact-additive-prefix-diagnosis' and delta['baseline_report_sha256']==sha(B/REPORT),'Prefix expansion baseline differs')
 need(delta['canonical_graph_sha256']==contract['canonical_graph']['sha256'],'Prefix expansion canonical graph differs')
 need(set(delta['automatic_new_exclusions'])==names and delta['changed_old_report_fields']==257,'Prefix expansion names/count differs')
 need(delta['all_other_old_fields_exact_after_global_census_maintenance'] and delta['checker_logic_unchanged'] and delta['old_dependency_count_changes']==[] and delta['old_exclusions_removed']==[],'Old policy altered beyond additive prefix expansion')
 for n in names:
  need(by[n]['module']=='Concise.NativeFrameKernelMeaning' and by[n]['kind']=='theorem' and by[n]['axioms_audited'] and by[n]['axioms']==[],'Newly excluded declaration identity/AX differs')
 result=deepcopy(baseline);seen=set();groups=Counter()
 for change in delta['deltas']:
  p=change['path'];need(len(p)==4 and p[-1]=='forbidden_absent' and tuple(p) not in seen,'Unreviewed duplicate/non-exclusion delta')
  seen.add(tuple(p));groups[tuple(p[:2])]+=1;target=result
  for k in p[:-1]:target=target[k]
  need(target[p[-1]]==change['old'] and change['removed']==[] and set(change['added'])==names,'Old prefix field or additions differ')
  need(set(change['old']).isdisjoint(names) and change['new']==sorted(set(change['old'])|names),'Old exclusion removal/reordering/unreviewed addition')
  target[p[-1]]=change['new']
 need(len(seen)==257 and dict(groups)=={('geometric_construction_audit','routes'):18,('native_datum_audit','routes'):18,('native_datum_audit','all_owned_routes'):221},'Prefix delta scope differs')
 return result,record

def context(pins=None):
 if pins is None:pins=read(D/'inputs.json')
 need(pins['ready'] is True and pins['pending']==[],'Inputs not sealed')
 need(review_guard(pins['workflow_review']['sha256'])==pins['workflow_review'],'Workflow review path differs')
 contract=read(D/'workflow-contract.json')
 need(contract['ready'] is True and contract['pending']==[],'Private workflow contract not complete')
 need(sha(D/'workflow-contract.json')==pins['workflow_contract_sha256'],'Contract changed after sealing')
 need(sha(B/'manifest.json')==contract['baseline_manifest_sha256']=='e9b2c05580ca716eae664c28e3cb187a10019b2634c39fdc3eee68ec28a956ff','Baseline manifest changed')
 bm=read(B/'manifest.json')
 need(len(bm['files'])==415 and bm['source_count']==140 and set(bm['source_origins'])==set(bm['files']),'Baseline inventory differs')
 for p,h in bm['files'].items():
  need(not (B/p).is_symlink() and sha(B/p)==h,'Frozen baseline changed: '+p)
  rooted(bm['source_origins'][p])
 for p,h in pins['immutable_files'].items():need(sha(rooted(p))==h,'Pinned evidence changed: '+p)
 for p,h in contract['baseline_workflow_helpers'].items():need(sha(rooted(p))==h,'Old140 workflow helper changed')
 need(contract['package_manifests'],'Canonical packages not sealed')
 for record in contract['package_manifests']:package(record)
 cohort=read(pin(contract['source_cohort']));plan=read(pin(contract['source_plan']))
 need(set(plan['new_stage_targets'].values())==NEW_SOURCES,'Reviewed source-plan scope differs')
 app_inputs=read(Q/'application-inputs.json');app=read(Q/'application-result.json')
 need(pin(contract['application_result'])==Q/'application-result.json','Application result path differs')
 need(app_inputs['ready'] is True and app_inputs['pending']==[],'Application inputs unready')
 need(sha(Q/'application-inputs.json')==contract['application_inputs_sha256']==app['application_inputs_sha256'],'Application inputs differ')
 need(sha(Q/'apply_candidate.py')==app['application_script_sha256'],'Application script differs')
 need(sha(Q/'application-review.json')==contract['application_review_sha256'],'Application review changed')
 ar=read(Q/'application-review.json')
 need(ar['status']=='passed' and ar['unresolved']==[] and ar['application_inputs_sha256']==app['application_inputs_sha256'] and ar['application_script_sha256']==app['application_script_sha256'],'Application review does not approve exact inputs/script')
 need(ar['changes']==app['changes'] and len(ar['changes'])==contract['expected_application_writes']==35,'Reviewed35 application targets differ')
 need(app['status']=='applied-awaiting-fresh-main-audit' and app['goal_status']=='active','Application not completed')
 need((app['source_count'],app['stages'],app['new_modules'],app['replaced_module_sources'])==(155,141,15,0),'Application scope differs')
 need(app_inputs['baseline_manifest_sha256']==contract['baseline_manifest_sha256'],'Application baseline differs')
 baseline=read(B/REPORT);report=read(R/REPORT);report_hash=sha(R/REPORT)
 need(report_hash==pins['main_report_sha256'] and report_hash!=bm['main_report_sha256'],'Main report not fresh')
 need(report['status']=='passed' and report['root']==str(R),'Main audit not passed')
 for area,checker_key,report_key,expected_report in [('main-audit','checker_sha256','main_report_sha256',report_hash),('foundation-audit','foundation_checker_sha256','foundation_report_sha256',pins['foundation_report_sha256'])]:
  run_path=Q/area/'result.json';run=read(run_path)
  need(pins['immutable_files'].get(str(run_path.relative_to(R)))==sha(run_path),'Fresh runner result not pinned: '+area)
  need(run['status']=='passed' and run['exit_code']==0 and run['source_hashes_unchanged'] is True,'Fresh actual runner not complete: '+area)
  need(run['application_sha256']==sha(Q/'application-result.json') and run[checker_key]==app[checker_key] and run[report_key]==expected_report,'Fresh runner lineage differs: '+area)
 need(app['old_main_report_sha256']==bm['main_report_sha256']==sha(B/REPORT),'Historical application baseline differs')
 current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
 need(len(current)==contract['expected_source_count']==155 and current==report['source_sha256']==app['source_sha256']==cohort['sources'],'Exact current155 source set differs')
 old=baseline['source_sha256']
 need(set(current)-set(old)==NEW_SOURCES and not set(old)-set(current),'Unexpected source additions/removals')
 need({p for p,h in old.items() if current[p]!=h}=={'Concise.lean'},'Old mathematical source changed')
 need({r['target'] for r in app_inputs['sources']}==NEW_SOURCES and len(app_inputs['sources'])==15,'Application source target set differs')
 for row in app_inputs['sources']:need(current[row['target']]==row['sha256'],'Reviewed source differs')
 need({r['stage']:r['target'] for r in app_inputs['sources']}==contract['new_stage_targets'],'Reviewed stage identities differ')
 need(current['Concise.lean']==app_inputs['umbrella_candidate']['sha256'],'Umbrella differs')
 need(sha(R/'scripts/check_concise.py')==report['audit_script_sha256']==app['checker_sha256']==app_inputs['checker_candidate']['sha256'],'Reviewed checker differs')
 need(sha(R/'scripts/check_foundation_core.py')==app['foundation_checker_sha256']==app_inputs['foundation_checker_candidate']['sha256'],'Reviewed foundation checker differs')
 need(report['audit_helpers_sha256']==baseline['audit_helpers_sha256'],'Exporter/helper set unexpectedly changed')
 for p,h in report['audit_helpers_sha256'].items():need(sha(rooted(p))==h,'Audit helper stale')
 need(set(report['axiom_union'])==STANDARD and set(report['owned_declaration_audit']['axiom_union'])==STANDARD,'Axiom boundary changed')
 need(report['import_report']['zfc_modules']==[],'ZFC module inventory changed')
 snapshot_helper=load_snapshot_helper();historical=read(pin(contract['historical_metadata_report']))
 snapshot_helper.check_metadata_adjustment(historical,R,contract['snapshot_metadata_adjustment'],historical['source_sha256'])
 snapshot=snapshot_helper.check_original_snapshot(report,R)
 raw=read(V/'concise-dependencies-raw.json');by={r['name']:r for r in raw}
 private=read(pin(contract['canonical_graph']));pb={r['name']:r for r in private}
 need(len(by)==len(raw) and len(pb)==len(private) and by.keys()==pb.keys(),'Private/main compiled inventory differs')
 for n,row in by.items():
  for k in ('module','kind','body_available'):need(row[k]==pb[n][k],'Private/main metadata differs: '+n+':'+k)
  for k in ('type_references','body_references'):need(sorted(row[k])==sorted(pb[n][k]),'Private/main reference differs: '+n+':'+k)
 owners={n:r for n,r in by.items() if r['module']=='Concise' or r['module'].startswith('Concise.')}
 new={n:r for n,r in owners.items() if r['module'] in NEW_MODULES}
 need(set(r['module'] for r in new.values())==NEW_MODULES,'Native module inventory differs')
 pax=read(pin(contract['canonical_axioms']));need(pax['status']=='passed','Canonical AX audit not passed')
 need(pax['owned_count']==len(pax['rows'])==len(new) and {r['name'] for r in pax['rows']}==set(new),'Canonical AX owner inventory differs')
 for row in pax['rows']:
  actual=by[row['name']]
  need(actual['axioms_audited'] and sorted(actual['axioms'])==sorted(row['builtin_axioms'])==sorted(row['memoized_axioms']),'Private/main AX differs: '+row['name'])
  if actual['module'] in CORE_MODULES:need(actual['axioms']==[],'Native core axioms are not empty')
 shared_ax=read(pin(contract['canonical_shared_axioms']))
 shared_names={'Concise.NativeGeometrySemantics.ContextHolds.eq_1','Concise.NativeIdealSemantics.EqHolds.eq_1'}
 need(shared_ax['status']=='passed' and shared_ax['owned_count']==len(shared_ax['rows'])==2 and {r['name'] for r in shared_ax['rows']}==shared_names,'Shared old-owner query inventory differs')
 need(shared_names.isdisjoint(new),'Shared old equations counted as new owners')
 for row in shared_ax['rows']:
  actual=by[row['name']]
  need(actual['module']==row['module']=='Concise.NativeCompanionMeaning' and actual['kind']==row['kind']=='theorem','Shared old-owner identity differs')
  need(actual['axioms_audited'] and sorted(actual['axioms'])==sorted(row['builtin_axioms'])==sorted(row['memoized_axioms']),'Shared fresh/main AX differs')
 audit_run_path=pin(contract['canonical_audit_run']);audit_run=read(audit_run_path)
 expected_fields(audit_run,contract['canonical_run_expectations'],'canonical strict run')
 need('-DwarningAsError=true' in audit_run['command'],'Canonical run not strict')
 audit_inputs_path=pin(contract['canonical_audit_inputs'])
 need(audit_inputs_path==audit_run_path.parent/'inputs.json' and audit_run['inputs_sha256']==sha(audit_inputs_path),'Canonical run input lineage differs')
 preservation=read(pin(contract['old_preservation']))
 expected_fields(preservation,contract['preservation_expectations'],'all-old preservation')
 need(set(contract['preservation_claims'])=={'raw_types','raw_bodies','universes','kinds','owners','axioms'} and all(contract['preservation_claims'].values()),'All-old raw preservation contract incomplete')
 census=read(pin(contract['canonical_census']))
 need(census['status']=='passed' and census['concise_modules']==155 and census['local_graph_rows']==len(raw),'Canonical census differs')
 need(len(owners)==report['owned_declaration_audit']['declaration_count']==census['owned_declarations'],'Main owned census differs')
 need(all(r['axioms_audited'] for r in owners.values()),'Main owned audit incomplete')
 need(sum(r['kind']=='theorem' for r in owners.values())==report['owned_declaration_audit']['theorem_count']==census['owned_theorems'],'Owned theorem count differs')
 need(report['theorem_count']==len(report['theorems'])==census['namespace_theorems'],'Public theorem count differs')
 oldraw=read(B/'verification/concise-dependencies-raw.json');oldby={r['name']:r for r in oldraw}
 need(len(oldby)==12162 and not oldby.keys()-by.keys() and by.keys()-oldby.keys()==set(new),'Old retirement or unreviewed addition')
 oldowners={n:r for n,r in oldby.items() if r['module']=='Concise' or r['module'].startswith('Concise.')}
 raw_comparison=read(pin(contract['old_raw_comparison']));raw_rows=raw_comparison['rows']
 need(raw_comparison['status']=='passed' and raw_comparison['variant_rows']==len(raw_rows)==len(oldowners)==5519,'Old raw comparison census differs')
 need({r['name'] for r in raw_rows}==set(oldowners),'Old raw comparison inventory differs')
 for row in raw_rows:
  need(row['old_name']==row['name'] and row['old_owner']==row['canonical_owner']==oldowners[row['name']]['module'],'Old raw comparison identity differs: '+row['name'])
  need(all(row[k] is True for k in ['raw_type_equal','raw_body_equal','universes_equal','kind_equal','metadata_and_recursor_rules_equal','owner_matches_branch','passed']),'Old raw declaration changed: '+row['name'])
 raw_run_path=pin(contract['old_raw_comparison_run']);raw_run=read(raw_run_path)
 need(raw_run['exit_code']==0 and raw_run['bound_inputs_unchanged'] is True and '-DwarningAsError=true' in raw_run['command'],'Old raw comparison strict run failed')
 need(raw_run['inputs_sha256']==sha(pin(contract['old_raw_comparison_inputs'])),'Old raw comparison input lineage differs')
 for n,previous in oldby.items():
  row=by[n]
  for k in ('module','kind','body_available','axioms_audited'):need(row[k]==previous[k],'Old compiled metadata changed: '+n+':'+k)
  for k in ('axioms','type_references','body_references'):need(sorted(row[k])==sorted(previous[k]),'Old compiled dependency changed: '+n+':'+k)
 script=R/'scripts/check_concise.py';spec=importlib.util.spec_from_file_location('current_native_checker',script);checker=importlib.util.module_from_spec(spec);exec(compile(script.read_text(),str(script),'exec'),checker.__dict__)
 results={}
 for key in ['certificate_route_audit','geometric_construction_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
  results[key]=getattr(checker,key)(raw);need(results[key]==report[key],'Main route replay differs: '+key)
 construction=results['geometric_construction_audit']
 for key in ['domain_frame_audit','scope_frame_bisector_audit']:need(getattr(checker,key)(raw,construction)==report[key],'Main route replay differs: '+key)
 boundary=read(V/'concise-completeness-type-axioms.json')
 need(checker.calibration_bisector_audit(raw,construction,boundary)==report['calibration_bisector_audit'],'Calibration audit replay differs')
 for key in ['incidence_validity_audit','kernel_pairing_audit','native_geometry_audit','native_datum_audit',contract['native_audit_key']]:
  results[key]=getattr(checker,key)(raw,construction,current);need(results[key]==report[key],'Main audit replay differs: '+key)
 def route_rows(value,path=()):
  if isinstance(value,dict):
   if 'local_dependency_count' in value and 'required_present' in value:yield path,value
   for key,child in value.items():yield from route_rows(child,path+(key,))
  elif isinstance(value,list):
   for key,child in enumerate(value):yield from route_rows(child,path+(key,))
 expected_old,prefix_record=expanded_old_report(baseline,contract,by)
 oldroutes=dict(route_rows(expected_old));newroutes=dict(route_rows(report))
 need(len(oldroutes)==930 and not oldroutes.keys()-newroutes.keys(),'Old route inventory differs')
 for path,row in oldroutes.items():need(newroutes[path]==row,'Old930 route contract changed beyond reviewed absent-prefix expansion: '+str(path))
 need(report['native_datum_audit']['all_owned_routes']==expected_old['native_datum_audit']['all_owned_routes'] and len(baseline['native_datum_audit']['all_owned_routes'])==327,'Old327 all-owner route gates changed')
 foundation=read(V/'foundation-core-audit.json');oldfoundation=read(B/'verification/foundation-core-audit.json')
 need(sha(V/'foundation-core-audit.json')==pins['foundation_report_sha256'] and pins['foundation_report_sha256']!=bm['foundation_report_sha256'],'Fresh foundation report required')
 need(foundation['status']=='passed' and foundation['axiom_union']==[],'Foundation audit not passed')
 need(set(foundation['source_sha256'])==set(oldfoundation['source_sha256'])|CORE_SOURCES,'Foundation source cohort differs')
 need(all(current[p]==h for p,h in foundation['source_sha256'].items()),'Foundation source hash stale')
 fm={p[:-5].replace('/','.') for p in foundation['source_sha256']}
 counts={m:{'declarations':sum(r['module']==m for r in owners.values()),'theorems':sum(r['module']==m and r['kind']=='theorem' for r in owners.values())} for m in fm}
 need(foundation['module_counts']==counts and foundation['declaration_count']==sum(v['declarations'] for v in counts.values()) and foundation['theorem_count']==sum(v['theorems'] for v in counts.values()),'Foundation/main owner census differs')
 need(all(r['axioms']==[] for r in owners.values() if r['module'] in fm),'Main core axiom set differs')
 need(sha(R/'scripts/check_source_ledger.py')==bm['files']['scripts/check_source_ledger.py'],'Source checker changed')
 deps=read(R/report['dependency_report'])
 for p,h in deps['reachable_source_sha256'].items():need(sha(rooted(p))==h,'Reachable source changed: '+p)
 for p,h in current.items():need(sha(rooted(p))==h,'Source changed during checking')
 need(sha(R/REPORT)==report_hash,'Report changed during checking')
 return {'pins':pins,'contract':contract,'application':app,'application_inputs':app_inputs,'baseline_manifest':bm,'baseline':baseline,'report':report,'report_sha256':report_hash,'current':current,'snapshot':snapshot,'counts':{'source_files':len(current),'public_theorems':report['theorem_count'],'owned_declarations':len(owners),'owned_theorems':report['owned_declaration_audit']['theorem_count'],'new_native_owned_declarations':len(new),'core_theorems':report['core_theorem_count'],'selected_route_records':len(newroutes),'foundation_declarations':foundation['declaration_count'],'foundation_theorems':foundation['theorem_count'],'foundation_modules':len(fm),'certificate_routes':len(results['certificate_route_audit']),'construction_routes':len(construction['routes']),'native_kernel_return_routes':len(results[contract['native_audit_key']]['routes']),'native_kernel_return_diagnostics':len(results[contract['native_audit_key']]['diagnostics']),'native_kernel_return_all_owned_routes':len(results[contract['native_audit_key']]['all_owned_routes']),'native_kernel_return_shared_owned_routes':results[contract['native_audit_key']]['shared_owned_gate_count'],'native_kernel_return_all_owned_contexts':sum(bool(row['diagnostic_suppliers_reached']) for row in results[contract['native_audit_key']]['all_owned_routes'].values())},'foundation':foundation,'preservation':preservation,'old_prefix_expansion_contract':prefix_record}
