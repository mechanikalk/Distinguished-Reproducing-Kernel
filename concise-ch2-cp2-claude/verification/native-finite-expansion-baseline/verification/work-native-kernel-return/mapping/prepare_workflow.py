from pathlib import Path
import json,hashlib,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-native-kernel-return';D=Q/'mapping';W=D/'workflow';OLD=R/'verification/work-native-datum-clauses/mapping/workflow';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
dump=lambda x:json.dumps(x,indent=2,ensure_ascii=False)+'\n'
read=lambda p:json.loads(p.read_text())
W.mkdir(exist_ok=True)
cohort=read(Q/'canonical-source-cohort.json');bm=read(B/'manifest.json'); names=[n.split('.')[-1] for n in cohort['new_modules']]
core=['NativeEqualityCore','NativeEqualityProblemCore','NativeKernelReturnCore','NativeKernelReturnProblemCore','NativeFrameKernelCore','NativeEqualityCodecs']
helpers=['common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py']
def migrate(text):
 # Move the two checkpoint populations simultaneously, without changing unrelated numerals.
 text=text.replace('140','@@NEW@@').replace('130','140').replace('@@NEW@@','155')
 text=text.replace('native-datum-clauses','native-kernel-return').replace('native_datum_clauses','native_kernel_return')
 text=text.replace('5192','5519').replace('11835','12162').replace('819','930')
 text=text.replace('126','@@STAGE@@').replace('116','126').replace('@@STAGE@@','141')
 text=text.replace('==43','==@@LINK@@').replace('==42','==43').replace('==@@LINK@@','==44')
 text=text.replace("'main_linked_manifests':43","'main_linked_manifests':44")
 text=text.replace('Expected43','Expected44').replace('all50','all51').replace('==50 and','==51 and')
 return text
for h in helpers:
 if h=='documentation.py':continue
 text=migrate((OLD/h).read_text())
 if h=='common.py':
  text=text.replace("'c0663b9d85185e63e8e54b6370d0847686ce908c0e2c88eae758a60a45f353ba'",repr(sha(B/'manifest.json')))
  text=text.replace("len(bm['files'])==403","len(bm['files'])==415")
  text=re.sub(r'^NAMES=.*$', 'NAMES='+repr(names),text,flags=re.M)
  text=re.sub(r'^CORE_MODULES=.*$', 'CORE_MODULES='+repr({'Concise.'+n for n in core}),text,flags=re.M)
  text=text.replace("==25,'Reviewed25", "==35,'Reviewed35")
  text=text.replace('(155,141,10,0)','(155,141,15,0)').replace("len(app_inputs['sources'])==10","len(app_inputs['sources'])==15")
  text=text.replace("'native_geometry_audit',contract['native_audit_key']", "'native_geometry_audit','native_datum_audit',contract['native_audit_key']")
  text=text.replace("for path,row in oldroutes.items():need(newroutes[path]==row,'Old930 route contract changed: '+str(path))", "for path,row in oldroutes.items():need(newroutes[path]==row,'Old930 route contract changed: '+str(path))\n need(report['native_datum_audit']['all_owned_routes']==baseline['native_datum_audit']['all_owned_routes'] and len(baseline['native_datum_audit']['all_owned_routes'])==327,'Old327 all-owner route gates changed')")
  text=text.replace('native_unique_pair','native_kernel_return')
 if h=='seal_inputs.py':text=text.replace('Ten pending','Fifteen pending')
 if h=='finalize_checkpoint.py':
  start=text.index('NOTE_SCOPE=');end=text.index('\ndef prepared',start)
  text=text[:start]+'''NOTE_SCOPE=('Two complete universally quantified kernel-return problems are encoded and checked: '
 'the signed two-point kernel under arbitrary unitary matrices, and its actual carried return '
 'matrix under the unit-direction and unit-phase premises. Generic equality derivations and '
 'complete numeral decoding supply truth; actual scalar-section packets retain proof/problem '
 'codes, every original section and arbitrary valuation registers through exact event histories. '
 'The source-frame endpoint extracts kernel carriage and both unit conditions directly from '
 'Reproduces. Explicit inherited scalar/basis and admission/history dependencies remain; '
 'arbitrary-code entailments exclude fixed certificates and old substantive frame/kernel laws. '
 'The full all-index/all-finite-expansion Specification, joint shared output/companion, input '
 'admission foundations, primitive realization coverage and scalar/logical foundations remain open. '
 'No old mathematical source, statement or proof is replaced.')
''' +text[end:]
  text=text.replace('New top ten-source','New top fifteen-source')
  text=text.replace("'new_internal_unique_pair_problem_schemas':1,'preserved_internal_geometric_formula_schemas':1", "'new_internal_kernel_return_problem_schemas':2,'preserved_internal_unique_pair_problem_schemas':1,'preserved_internal_geometric_formula_schemas':1")
  text=text.replace('native_unique_pair_context_diagnostics','native_kernel_return_context_diagnostics')
 if h=='check_final_freshness.py':
  text=text.replace('The complete companion existence-and-uniqueness problem is natively encoded, generically checked, stored and reproduced.','Two complete conditional whole-kernel return problems are natively encoded, generically checked, stored and reproduced, with explicit inherited context diagnostics.')
 (W/h).write_text(text)
plan={'status':'source-cohort-fixed-canonical-evidence-pending','ready':False,'pending':['Canonical155 census, fresh new AX and all-old raw preservation','Independent checker/application evidence','Fresh applied main/foundation audits'],
 'baseline_manifest':{'path':str((B/'manifest.json').relative_to(R)),'sha256':sha(B/'manifest.json')},'baseline_checkpoint_sha256':sha(R/'verification/work-native-datum-clauses/completed-checkpoint.json'),
 'source_cohort':{'path':str((Q/'canonical-source-cohort.json').relative_to(R)),'sha256':sha(Q/'canonical-source-cohort.json')},
 'new_stage_targets':{r['stage']:r['target'] for r in cohort['new_source_records']},'new_source_sha256':{r['target']:r['sha256'] for r in cohort['new_source_records']},'new_modules':cohort['new_modules'],
 'existing_source_changes':['Concise.lean'],'old_mathematical_source_changes':[],
 'baseline_counts':{'sources':140,'owners':5519,'owned_theorems':3790,'public_theorems':3480,'full_local_graph':12162,'selected_route_records':930,'additional_datum_owner_gates':327,'stages':126,'tops':43},
 'final_counts':{'sources':155,'stages':141,'tops':44,'application_writes':35,'finalizer_outputs':51,'owners':None,'owned_theorems':None,'public_theorems':None,'foundation':None,'routes':None},
 'preservation':{'old_raw_type_body_universe_kind_owner_axiom_exact':5519,'old_full_local_rows_exact':12162,'old_selected_routes_exact':930,'old_datum_owner_gates_exact':327,'ledger_semantic_records':695,'whole':35,'components':136,'corrections':3},
 'mutation_scope':{'ledger':['verification_report_sha256','verification_audit_started_utc'],'old_stages':'Preserve all126 original records/claims/sourcebytes; update only audited current report pointers.','old_tops':'Preserve43 source maps and claims; append current report as historical, update current report and add explicitly scoped kernel-return note.','docs':'Archive previous140 summary and refresh explicitly current figures and O05/O07/O10 only.','originals':'Raw1830 retained including metadata drift; independently rehash1823 nonmetadata,7 metadata and461 copiedDrk.'},
 'mathematical_scope':'Two exact conditional whole-kernel Problem schemas, both signs: arbitrary unitary matrix and actual carried-frame return. Full source sections, all registers, exact event history and four-return persist. Generic accepted truth follows decoded generic equality proofs. No source-ledger promotion.',
 'open_scope':['Every index and every arbitrary finite section expansion','One full shared-witness/output native Specification','Input kernel, unit-phase and unit-direction admission basis','Primitive-realization coverage and uniqueness','Scalar, logical, section and trusted-kernel foundations'],
 'main_writes':False,'goal_status':'active'}
(D/'metadata-finalization-plan-source-fixed.json').write_text(dump(plan))
contract=read(OLD/'workflow-contract.json');contract.update(ready=False,pending=plan['pending'],baseline_manifest_sha256=sha(B/'manifest.json'),source_cohort=plan['source_cohort'],source_plan={'path':str((D/'metadata-finalization-plan-source-fixed.json').relative_to(R)),'sha256':sha(D/'metadata-finalization-plan-source-fixed.json')},new_stage_targets=plan['new_stage_targets'],expected_source_count=155,expected_stage_count=141,expected_current_links=44,expected_application_writes=35,native_audit_key='native_kernel_return_audit')
for k in ['application_inputs_sha256','application_review_sha256','application_result','canonical_graph','canonical_axioms','canonical_census','canonical_audit_run','canonical_audit_inputs','old_preservation','old_raw_comparison','old_raw_comparison_run','old_raw_comparison_inputs','checker_contract','ready_top']:contract[k]=None
contract['package_manifests']=[];contract['canonical_run_expectations']=[];contract['preservation_expectations']=[]
contract['baseline_workflow_helpers']={str((OLD/h).relative_to(R)):sha(OLD/h) for h in helpers}
contract['execution_boundary']='Unready source-fixed contract; no application or fresh audit success claimed. Exact canonical, checker, application, and run evidence required before sealing.'
(W/'workflow-contract-source-fixed.json').write_text(dump(contract))
print(dump({'status':'prepared-unready','plan_sha256':sha(D/'metadata-finalization-plan-source-fixed.json'),'helpers':[h for h in helpers if (W/h).exists()]}))
