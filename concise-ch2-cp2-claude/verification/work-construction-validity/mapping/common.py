"""Guards for the exact 112-source incidence-validity checkpoint; no writes."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, sys
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q=R/'verification/work-construction-validity';D=Path(__file__).resolve().parent
B=R/'verification/incidence-validity-baseline';V=R/'verification'
REPORT='verification/concise-audit.json';LEDGER='provenance/compact-dual-source-ledger.json'
RECONCILIATION='verification/integration-incidence-validity-reconciliation.json'
FRESHNESS='verification/integration-incidence-validity-final-freshness.json'
DOCS=['README.md','docs/foundations-audit.md','docs/concise-obligations.md','docs/compact-dual-source-ledger.md','docs/next-algebraic-mappings.md']
STANDARD={'Classical.choice','Quot.sound','propext'}
NEW_SOURCE='Concise/IncidenceValidity.lean'
CHANGED={'Concise/IncidenceSolution.lean','Concise/SignedIncidenceSolution.lean','Concise/FieldIncidenceSolution.lean','Concise/PowerCertificateSemantics.lean'}
NEW_TOP='verification/integration-incidence-validity.json'
HELPERS={'common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py'}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
dump=lambda x:json.dumps(x,indent=2,ensure_ascii=False)+'\n'
now=lambda:datetime.now(timezone.utc).isoformat()
def need(ok,message):
 if not ok:raise ValueError(message)
def rooted(p):
 p=R/p;need(p.resolve().is_relative_to(R.resolve()) and not p.is_symlink(),'Unsafe separate-copy path: '+str(p));return p

def review_guard(digest):
 p=D/'independent-review.json';need(sha(p)==digest,'Independent review hash differs');r=read(p)
 need(r['status']=='passed' and r['unresolved']==[],'Independent review has unresolved issues')
 need(set(r['reviewed_helpers'])==HELPERS,'Incomplete helper review')
 for n,h in r['reviewed_helpers'].items():need(sha(D/n)==h,'Reviewed helper changed: '+n)
 return {'path':str(p.relative_to(R)),'sha256':digest}

def load_snapshot_helper():
 p=R/'verification/work-calibration-bisector/mapping/metadata-aware/metadata_snapshot.py'
 need(sha(p)=='8f7fc7f827dc1505a050cdd272d8c0dea700742714635f79103a3b8e7ae3c478','Historical snapshot helper changed')
 spec=importlib.util.spec_from_file_location('incidence_snapshot_predecessor',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def context(pins=None):
 if pins is None:pins=read(D/'inputs.json')
 need(pins['ready'] is True and pins['pending']==[],'Inputs not sealed')
 need(review_guard(pins['workflow_review']['sha256'])==pins['workflow_review'],'Workflow review path differs')
 need(sha(B/'manifest.json')==pins['baseline_manifest_sha256']=='ba23feb508214677e6cd3ac08f90775694cf21da4ff561028032852234f92ea3','Baseline manifest changed')
 baseline_manifest=read(B/'manifest.json')
 for p,h in baseline_manifest['files'].items():need(sha(B/p)==h,'Frozen baseline changed: '+p)
 for p,h in pins['immutable_files'].items():need(sha(rooted(p))==h,'Pinned private evidence changed: '+p)
 for p in pins['package_manifests']:
  manifest=read(rooted(p))
  for rel,digest in manifest['files'].items():
   need(isinstance(digest,str) and sha(rooted(str(Path(p).parent/rel)))==digest,'Preserved package file changed: '+p+':'+rel)
 app=read(Q/'application-result.json');app_inputs=read(Q/'application-inputs.json')
 need(app['application_inputs_sha256']==sha(Q/'application-inputs.json') and app['application_script_sha256']==sha(Q/'apply_candidate.py'),'Application lineage differs')
 need(sha(Q/'application-review.json')=='5f416957811d8353fe1d3a34bc54dcb9aafbc39aa84adc93bf3a0507a3583568','Independent application review changed')
 application_review=read(Q/'application-review.json')
 need(application_review['status']=='passed' and application_review['unresolved']==[] and application_review['application_inputs_sha256']==app['application_inputs_sha256'] and application_review['application_script_sha256']==app['application_script_sha256'],'Application review does not approve exact applied inputs/script')
 need(application_review['reviewed_changes']==app['changes'] and application_review['reviewed_write_count']==14,'Application write set differs from reviewed14 targets')
 need(app['status']=='applied-awaiting-fresh-main-audit' and app['goal_status']=='active','Application not completed')
 need((app['source_count'],app['stages'],app['new_modules'],app['replaced_module_sources'],app['changed_theorem_bodies'])==(112,95,1,4,5),'Application scope changed')
 baseline=read(B/REPORT);report=read(R/REPORT);report_hash=sha(R/REPORT)
 need(report_hash==pins['main_report_sha256'] and report_hash!=baseline_manifest['main_report_sha256'],'Main report not fresh')
 need(report['status']=='passed' and report['root']==str(R),'Main audit not passed')
 need(app['old_main_report_sha256']==baseline_manifest['main_report_sha256']==sha(B/REPORT),'Historical application baseline differs')
 current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
 need(len(current)==112 and current==report['source_sha256']==app['source_sha256'],'Exact current112 source set differs')
 old=baseline['source_sha256'];need(set(current)-set(old)=={NEW_SOURCE} and not set(old)-set(current),'Unexpected source additions/removals')
 need({p for p,h in old.items() if current[p]!=h}==CHANGED|{'Concise.lean'},'Unexpected changed source')
 for row in app_inputs['sources']:need(current[row['target']]==row['sha256'],'Reviewed source differs')
 need(current['Concise.lean']==app_inputs['umbrella_candidate']['sha256'],'Umbrella differs')
 need(sha(R/'scripts/check_concise.py')==report['audit_script_sha256']==app['checker_sha256']==app_inputs['checker_candidate']['sha256'],'Reviewed checker differs')
 need(report['audit_helpers_sha256']==baseline['audit_helpers_sha256'],'Exporter/helper set unexpectedly changed')
 for p,h in report['audit_helpers_sha256'].items():need(sha(rooted(p))==h,'Audit helper stale')
 need(set(report['axiom_union'])==STANDARD and set(report['owned_declaration_audit']['axiom_union'])==STANDARD,'Axiom boundary changed')
 need(report['import_report']['zfc_modules']==[],'ZFC module inventory changed')
 snapshot_helper=load_snapshot_helper()
 # The metadata adjustment is historical111/6e44 evidence. Bind it to that frozen
 # baseline, then bind current112/f1eb via the independently reviewed application.
 adjustment=pins['snapshot_metadata_adjustment']
 snapshot_helper.check_metadata_adjustment(baseline,R,adjustment,old)
 snapshot=snapshot_helper.check_original_snapshot(report,R)
 raw=read(V/'concise-dependencies-raw.json');by_name={r['name']:r for r in raw}
 need(len(by_name)==len(raw),'Duplicate current compiled name')
 need(sha(D/'baseline111-local-raw.json')=='82eea74d4cdb74330a4e243c60e98f69d7a8f044b904ee82e5ad2452ab1607bf','Frozen full111 raw graph changed')
 oldraw=read(D/'baseline111-local-raw.json');oldby={r['name']:r for r in oldraw}
 cp=R/'verification/incidence-validity-candidate-checkpoint'
 private=read(cp/'local-references-raw.json');privateby={r['name']:r for r in private}
 need(len(privateby)==len(private)==len(by_name)==10913 and by_name.keys()==privateby.keys(),'Private/main reference inventory differs')
 for n,row in by_name.items():
  for key in ('module','kind','body_available'):need(row[key]==privateby[n][key],'Private/main compiled metadata differs: '+n)
  for key in ('type_references','body_references'):need(sorted(row[key])==sorted(privateby[n][key]),'Private/main reference differs: '+n)
 privateaxioms=read(cp/'owned-axioms.json');need(privateaxioms['status']=='passed' and len(privateaxioms['rows'])==269,'Private AX census differs')
 for row in privateaxioms['rows']:
  actual=by_name[row['name']]
  need(actual['axioms_audited'] and sorted(actual['axioms'])==sorted(row['builtin_axioms'])==sorted(row['memoized_axioms']),'Private/main AX differs')
 own=lambda row:row['module']=='Concise' or row['module'].startswith('Concise.')
 owners={n:r for n,r in by_name.items() if own(r)}
 need(len(owners)==report['owned_declaration_audit']['declaration_count']==4270 and all(r['axioms_audited'] for r in owners.values()),'Main owned census/audit incomplete')
 need(sum(r['kind']=='theorem' for r in owners.values())==report['owned_declaration_audit']['theorem_count']==3069,'Main theorem ownership count differs')
 retirement='Concise.PowerCertificateSemantics.power_valid_of_formula._simp_1_4'
 need(oldby.keys()-by_name.keys()=={retirement},'Unexpected declaration retirement')
 need(not any(retirement in r['type_references']+r['body_references'] for r in by_name.values()),'Retired declaration still referenced')
 changed_bodies=set(read(R/'verification/incidence-validity-proof-replacement-checkpoint/preservation.json')['allowed_changed_bodies'])
 need(len(changed_bodies)==5,'Five proof-body contract changed')
 actualchanges=set()
 for n,previous in oldby.items():
  if n==retirement:continue
  row=by_name[n]
  for k in previous:
   if k=='body_references':continue
   a,b=previous[k],row[k]
   need((sorted(a)==sorted(b)) if isinstance(a,list) else a==b,'Unexpected old compiled field change: '+n+':'+k)
  if sorted(previous['body_references'])!=sorted(row['body_references']):actualchanges.add(n)
 need(actualchanges==changed_bodies,'Unexpected old proof body reference changes')
 need(len(by_name.keys()-oldby.keys())==16 and all(by_name[n]['module']=='Concise.IncidenceValidity' for n in by_name.keys()-oldby.keys()),'New owner scope differs')
 script=R/'scripts/check_concise.py';spec=importlib.util.spec_from_file_location('current_incidence_checker',script);checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
 results={}
 for key in ['certificate_route_audit','geometric_construction_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
  results[key]=getattr(checker,key)(raw);need(results[key]==report[key],'Main route replay differs: '+key)
 construction=results['geometric_construction_audit']
 for key in ['domain_frame_audit','scope_frame_bisector_audit']:
  need(getattr(checker,key)(raw,construction)==report[key],'Main route replay differs: '+key)
 boundary=read(V/'concise-completeness-type-axioms.json')
 need(checker.calibration_bisector_audit(raw,construction,boundary)==report['calibration_bisector_audit'],'Prior calibration audit replay differs')
 newaudit=checker.incidence_validity_audit(raw,construction,current);need(newaudit==report['incidence_validity_audit'],'New39 route replay differs')
 need(newaudit['route_counts']=={'bridge':14,'actual_proof':5,'consumer':20},'New route partition changed')
 need(len(results['certificate_route_audit'])==122 and len(construction['routes'])==245,'Old/new audit route counts differ')
 foundation=read(V/'foundation-core-audit.json');need(sha(V/'foundation-core-audit.json')==pins['foundation_report_sha256']==read(B/'verification/integration-calibration-bisector-reconciliation.json')['foundation_report_sha256'],'Independent foundation report changed')
 need(not foundation['axiom_union'] and all(current[p]==h for p,h in foundation['source_sha256'].items()),'Foundation report stale')
 need(sha(R/'scripts/check_source_ledger.py')==baseline_manifest['files']['scripts/check_source_ledger.py'],'Source checker changed')
 deps=read(R/report['dependency_report'])
 for p,h in deps['reachable_source_sha256'].items():need(sha(rooted(p))==h,'Reachable source changed: '+p)
 for p,h in current.items():need(sha(rooted(p))==h,'Source changed during checking')
 need(sha(R/REPORT)==report_hash,'Report changed during checking')
 return {'pins':pins,'application':app,'application_inputs':app_inputs,'baseline_manifest':baseline_manifest,'baseline':baseline,'report':report,'report_sha256':report_hash,'current':current,'snapshot':snapshot,'counts':{'source_files':len(current),'public_theorems':report['theorem_count'],'owned_declarations':len(owners),'owned_theorems':report['owned_declaration_audit']['theorem_count'],'certificate_routes':122,'construction_routes':245,'incidence_validity_routes':39},'foundation':foundation,'changed_bodies':sorted(changed_bodies)}
