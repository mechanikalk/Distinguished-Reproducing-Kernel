"""Read-only guards for the exact119-source lower-validity/pairing checkpoint."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q=R/'verification/work-kernel-pairing';D=Path(__file__).resolve().parent
B=R/'verification/kernel-pairing-baseline';V=R/'verification'
REPORT='verification/concise-audit.json';LEDGER='provenance/compact-dual-source-ledger.json'
RECONCILIATION='verification/integration-kernel-pairing-reconciliation.json'
FRESHNESS='verification/integration-kernel-pairing-final-freshness.json'
DOCS=['README.md','docs/foundations-audit.md','docs/concise-obligations.md','docs/compact-dual-source-ledger.md','docs/next-algebraic-mappings.md']
STANDARD={'Classical.choice','Quot.sound','propext'}
MATH_MODULES={'Concise.'+n for n in ['PairingRecovery','PairingMember','NoncompactPairing','NoncompactPairingMember','PhaseRecovery','PhasePairingMember']}
BASE_SOURCE='Concise/IncidenceValidityBase.lean';HIGH_SOURCE='Concise/IncidenceValidity.lean'
NEW_SOURCES={BASE_SOURCE}|{n.replace('.','/')+'.lean' for n in MATH_MODULES}
CHANGED={HIGH_SOURCE,'Concise/ProjectiveArithmetic.lean','Concise/CarriedArithmetic.lean'}
NEW_TOP='verification/integration-kernel-pairing.json'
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
 spec=importlib.util.spec_from_file_location('kernel_snapshot_predecessor',p);m=importlib.util.module_from_spec(spec);exec(compile(p.read_text(),str(p),'exec'),m.__dict__);return m

def context(pins=None):
 if pins is None:pins=read(D/'inputs.json')
 need(pins['ready'] is True and pins['pending']==[],'Inputs not sealed')
 need(review_guard(pins['workflow_review']['sha256'])==pins['workflow_review'],'Workflow review path differs')
 contract=read(D/'workflow-contract.json')
 need(contract['ready'] is True and contract['pending']==[],'Private workflow contract not complete')
 need(sha(D/'workflow-contract.json')==pins['workflow_contract_sha256'],'Contract changed after sealing')
 need(sha(B/'manifest.json')==contract['baseline_manifest_sha256']=='eb448bccfc3e977b76e52856480382a0da948bd7c1011fd120be1a3bcfa9b79e','Baseline manifest changed')
 bm=read(B/'manifest.json')
 need(len(bm['files'])==431 and bm['source_count']==112 and set(bm['source_origins'])==set(bm['files']),'Baseline inventory differs')
 # Virtual private-candidates keys are copy paths; source_origins supplies their
 # real origins. After application only immutable copies are expected unchanged.
 for p,h in bm['files'].items():
  need(not (B/p).is_symlink() and sha(B/p)==h,'Frozen baseline changed: '+p)
  rooted(bm['source_origins'][p])
 for p,h in pins['immutable_files'].items():need(sha(rooted(p))==h,'Pinned evidence changed: '+p)
 for p,h in contract['baseline_workflow_helpers'].items():need(sha(rooted(p))==h,'Old112 workflow helper changed')
 for record in contract['package_manifests']:package(record)
 lower_manifest=package(contract['lower_preservation_manifest'])
 lower_dir=pin(contract['lower_preservation_manifest']).parent
 lower=read(lower_dir/'contracts.json')
 need(lower_manifest['raw_types_and_universes_preserved'] and lower_manifest['compared_owned_declarations']==2367 and lower_manifest['intentional_proof_replacements']==6,'Lower preservation scope changed')
 cohort=read(pin(contract['source_cohort']));plan=read(pin(contract['source_plan']))
 need(cohort['source_count']==119 and set(cohort['sources'])==set(plan['provisional_source_delta']['canonical_source_hashes'])|set(bm['source_sha256']),'Source cohort identity changed')
 app_inputs=read(Q/'application-inputs.json');app=read(Q/'application-result.json')
 need(pin(contract['application_result'])==Q/'application-result.json','Application result pin path differs')
 need(app_inputs['ready'] is True and app_inputs['pending']==[],'Application inputs unready')
 need(sha(Q/'application-inputs.json')==contract['application_inputs_sha256']==app['application_inputs_sha256'],'Application inputs differ')
 need(sha(Q/'apply_candidate.py')==app['application_script_sha256'],'Application script differs')
 need(sha(Q/'application-review.json')==contract['application_review_sha256'],'Independent application review changed')
 ar=read(Q/'application-review.json')
 need(ar['status']=='passed' and ar['unresolved']==[] and ar['application_inputs_sha256']==app['application_inputs_sha256'] and ar['application_script_sha256']==app['application_script_sha256'],'Application review does not approve exact inputs/script')
 need(ar['changes']==app['changes'] and len(ar['changes'])==24,'Reviewed application write set differs from exact24 targets')
 need(app['status']=='applied-awaiting-fresh-main-audit' and app['goal_status']=='active','Application not completed')
 need((app['source_count'],app['stages'],app['new_modules'],app['replaced_module_sources'],
       app['changed_public_theorem_bodies'],app['ownership_transfers'])==(119,105,7,3,6,11)
      and app['private_helper_reelaborated'] is True,'Application scope differs')
 need(app_inputs['baseline_manifest_sha256']==contract['baseline_manifest_sha256'],'Application baseline differs')
 baseline=read(B/REPORT);report=read(R/REPORT);report_hash=sha(R/REPORT)
 need(report_hash==pins['main_report_sha256'] and report_hash!=bm['main_report_sha256'],'Main report not fresh')
 need(report['status']=='passed' and report['root']==str(R),'Main audit not passed')
 need(app['old_main_report_sha256']==bm['main_report_sha256']==sha(B/REPORT),'Historical application baseline differs')
 current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
 need(len(current)==119 and current==report['source_sha256']==app['source_sha256']==cohort['sources'],'Exact current119 source set differs')
 old=baseline['source_sha256']
 need(set(current)-set(old)==NEW_SOURCES and not set(old)-set(current),'Unexpected source additions/removals')
 need({p for p,h in old.items() if current[p]!=h}==CHANGED|{'Concise.lean'},'Unexpected changed source')
 need({r['target'] for r in app_inputs['sources']}==NEW_SOURCES|CHANGED and len(app_inputs['sources'])==10,'Application source target set differs')
 for row in app_inputs['sources']:need(current[row['target']]==row['sha256'],'Reviewed source differs')
 need({r['stage']:r['target'] for r in app_inputs['sources']}==contract['new_stage_targets'],'Reviewed stage identities differ')
 need(current['Concise.lean']==app_inputs['umbrella_candidate']['sha256'],'Umbrella differs')
 need(sha(R/'scripts/check_concise.py')==report['audit_script_sha256']==app['checker_sha256']==app_inputs['checker_candidate']['sha256'],'Reviewed checker differs')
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
 pax=read(pin(contract['canonical_axioms']))
 need(pax['status']=='passed','Canonical AX audit not passed')
 audit_run_path=pin(contract['canonical_audit_run']);audit_run=read(audit_run_path)
 need(audit_run['returncode']==0 and '-DwarningAsError=true' in audit_run['command'] and
      audit_run['inputs_sha256']==sha(audit_run_path.parent/'run-inputs.json') and
      audit_run['candidate119_sources_and_bound_artifacts_unchanged'] is True and
      audit_run['main112_sources_unchanged'] is True and
      audit_run['full_main_axiom_audit_claimed'] is False,'Canonical terminal run/input lineage differs')
 need(pax['owned_count']==len(pax['rows'])==91 and len({r['name'] for r in pax['rows']})==91,'Focused canonical AX inventory differs')
 for row in pax['rows']:
  actual=by[row['name']]
  need(actual['axioms_audited'] and sorted(actual['axioms'])==sorted(row['builtin_axioms'])==sorted(row['memoized_axioms']),'Private/main AX differs: '+row['name'])
 own=lambda row:row['module']=='Concise' or row['module'].startswith('Concise.')
 owners={n:r for n,r in by.items() if own(r)};math={n:r for n,r in owners.items() if r['module'] in MATH_MODULES}
 focused_expected=set(math)|{n for n,r in owners.items() if r['module'] in {'Concise.IncidenceValidityBase','Concise.IncidenceValidity'}}|set(lower['allowed_changed_bodies'])
 need(focused_expected=={r['name'] for r in pax['rows']},'Focused91 math/split/replacement owner set differs')
 need(len(owners)==report['owned_declaration_audit']['declaration_count']==cohort['main_owned_expected'],'Main owned census differs')
 need(all(r['axioms_audited'] for r in owners.values()),'Main owned audit incomplete')
 need(sum(r['kind']=='theorem' for r in owners.values())==report['owned_declaration_audit']['theorem_count']==cohort['main_owned_theorems_expected'],'Owned theorem count differs')
 need(report['theorem_count']==len(report['theorems'])==cohort['main_namespace_theorems_expected'],'Public theorem count differs')
 need(len(math)==cohort['new_math_owners_expected']==69,'Six-module new math census differs')
 oldraw=read(B/'verification/concise-dependencies-raw.json');oldby={r['name']:r for r in oldraw}
 rename=lower['private_rename'];need(len(rename)==1,'Private rename scope differs')
 need(oldby.keys()-by.keys()==rename.keys(),'Unexpected old declaration retirement')
 need(by.keys()-oldby.keys()==set(math)|set(rename.values()),'Unexpected new declaration scope')
 transfers=set(lower['transferred_old_names']);changed=set(lower['allowed_changed_bodies'])
 need(len(transfers)==11 and len(changed)==6,'Lower replacement scope differs')
 actual_body_changes=set()
 for n,previous in oldby.items():
  successor=rename.get(n,n);row=by[successor]
  expected_module='Concise.IncidenceValidityBase' if n in transfers else previous['module']
  need(row['module']==expected_module,'Unexpected old declaration ownership: '+n)
  for k in ('kind','body_available','axioms_audited'):need(row[k]==previous[k],'Old compiled metadata changed: '+n+':'+k)
  need(sorted(row['axioms'])==sorted(previous['axioms']),'Old axiom set changed: '+n)
  mapped=lambda xs:sorted(rename.get(x,x) for x in xs)
  need(sorted(row['type_references'])==mapped(previous['type_references']),'Old local type references changed: '+n)
  if sorted(row['body_references'])!=mapped(previous['body_references']):actual_body_changes.add(n)
 need(actual_body_changes==changed,'Unexpected local body-reference changes after private-name normalization')
 for retired in rename:need(not any(retired in r['type_references']+r['body_references'] for r in by.values()),'Old private helper still referenced')
 script=R/'scripts/check_concise.py';spec=importlib.util.spec_from_file_location('current_kernel_checker',script);checker=importlib.util.module_from_spec(spec);exec(compile(script.read_text(),str(script),'exec'),checker.__dict__)
 results={}
 for key in ['certificate_route_audit','geometric_construction_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
  results[key]=getattr(checker,key)(raw);need(results[key]==report[key],'Main route replay differs: '+key)
 construction=results['geometric_construction_audit']
 for key in ['domain_frame_audit','scope_frame_bisector_audit']:need(getattr(checker,key)(raw,construction)==report[key],'Main route replay differs: '+key)
 boundary=read(V/'concise-completeness-type-axioms.json')
 need(checker.calibration_bisector_audit(raw,construction,boundary)==report['calibration_bisector_audit'],'Calibration audit replay differs')
 incidence=checker.incidence_validity_audit(raw,construction,current)
 need(incidence==report['incidence_validity_audit'] and incidence['route_counts']=={'bridge':14,'actual_proof':5,'consumer':20,'lower_data':6},'Lower validity route replay differs')
 need(incidence['owned_declaration_count']==16 and incidence['owned_module']['declaration_count']==5 and incidence['owned_modules']['Concise.IncidenceValidityBase']['declaration_count']==11,'Split ownership audit differs')
 pairing=checker.kernel_pairing_audit(raw,construction,current)
 need(pairing==report['kernel_pairing_audit'] and pairing['owned_declaration_count']==len(math),'Kernel pairing replay differs')
 census=read(pin(contract['canonical_census']))
 expected_census={k:census[k] for k in ['local_graph_rows','owned_declarations','owned_theorems','namespace_theorems']}
 expected_census['source_count']=census['concise_modules']
 need(census['status']=='passed' and pairing['compiled_census']==expected_census,'Canonical/main census differs')
 foundation=read(V/'foundation-core-audit.json')
 need(sha(V/'foundation-core-audit.json')==pins['foundation_report_sha256']==bm['foundation_report_sha256'],'Independent foundation report changed')
 need(not foundation['axiom_union'] and all(current[p]==h for p,h in foundation['source_sha256'].items()),'Foundation report stale')
 need(sha(R/'scripts/check_source_ledger.py')==bm['files']['scripts/check_source_ledger.py'],'Source checker changed')
 deps=read(R/report['dependency_report'])
 for p,h in deps['reachable_source_sha256'].items():need(sha(rooted(p))==h,'Reachable source changed: '+p)
 for p,h in current.items():need(sha(rooted(p))==h,'Source changed during checking')
 need(sha(R/REPORT)==report_hash,'Report changed during checking')
 return {'pins':pins,'contract':contract,'application':app,'application_inputs':app_inputs,'baseline_manifest':bm,'baseline':baseline,'report':report,'report_sha256':report_hash,'current':current,'snapshot':snapshot,'counts':{'source_files':len(current),'public_theorems':report['theorem_count'],'owned_declarations':len(owners),'owned_theorems':report['owned_declaration_audit']['theorem_count'],'new_math_owned_declarations':len(math),'certificate_routes':len(results['certificate_route_audit']),'construction_routes':len(construction['routes']),'incidence_validity_routes':sum(incidence['route_counts'].values()),'kernel_pairing_routes':pairing['route_count'],'kernel_pairing_diagnostics':pairing['diagnostic_route_count']},'foundation':foundation,'changed_bodies':sorted(changed),'lower_contract':lower,'lower_preservation':lower_manifest}
