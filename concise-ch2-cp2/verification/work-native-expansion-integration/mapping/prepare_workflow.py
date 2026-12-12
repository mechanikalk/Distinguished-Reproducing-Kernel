"""Prepare private166 workflow; change explicit identifiers and Python number tokens only."""
from pathlib import Path
import io,tokenize,hashlib,json,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-native-expansion-integration';D=Q/'mapping';W=D/'workflow';OLD=R/'verification/work-native-kernel-return/mapping/workflow';B=R/'verification/native-finite-expansion-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());dump=lambda x:json.dumps(x,indent=2,ensure_ascii=False)+'\n'
W.mkdir(exist_ok=True)
cohort=read(Q/'canonical-source-cohort.json');bm=read(B/'manifest.json');names=[n.split('.')[-1] for n in cohort['new_modules']]
core=['NativeAdjointKernelCore','NativeFiniteSumCore','NativeExpansionCore','NativeFiniteSumCodecs']
helpers=['common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py']
def number_tokens(text,mapping):
 tokens=[]
 for tok in tokenize.generate_tokens(io.StringIO(text).readline):
  if tok.type==tokenize.NUMBER and tok.string in mapping:tok=tok._replace(string=mapping[tok.string])
  tokens.append(tok)
 return tokenize.untokenize(tokens)
def once(text,a,b):
 assert text.count(a)==1,(a,text.count(a));return text.replace(a,b,1)
for h in helpers:
 if h=='documentation.py':continue
 text=(OLD/h).read_text()
 text=text.replace('work-native-kernel-return','work-native-expansion-integration').replace('native-kernel-return-baseline','native-finite-expansion-baseline').replace('integration-native-kernel-return','integration-native-finite-expansion')
 text=number_tokens(text,{'140':'155','155':'166','126':'141','141':'152','43':'44','44':'45','51':'52','5519':'5926','12162':'12569','930':'1032','415':'476'})
 for a,b in [('frozen140','frozen155'),('Old140','Old155'),('current155','current166'),('Prepared155','Prepared166'),('reviewed155','reviewed166'),('current155','current166'),('Exact155','Exact166'),('140-to155','155-to166'),('exact current155','exact current166'),('Old930','Old1032'),('all51','all52'),('Expected44','Expected45')]:text=text.replace(a,b)
 if h=='common.py':
  text=once(text,"'e9b2c05580ca716eae664c28e3cb187a10019b2634c39fdc3eee68ec28a956ff'",repr(sha(B/'manifest.json')))
  text=re.sub(r'^NAMES=.*$', 'NAMES='+repr(names),text,flags=re.M)
  text=re.sub(r'^CORE_MODULES=.*$', 'CORE_MODULES='+repr({'Concise.'+n for n in core}),text,flags=re.M)
  start=text.index('def expanded_old_report(');end=text.index('\ndef context(',start);text=text[:start]+text[end+1:]
  text=once(text,"contract['expected_application_writes']==35,'Reviewed35", "contract['expected_application_writes']==27,'Reviewed27")
  text=once(text,'(166,152,15,0)','(166,152,11,0)')
  text=once(text,"len(app_inputs['sources'])==15","len(app_inputs['sources'])==11")
  start=text.index(" shared_ax=read(pin(contract['canonical_shared_axioms']))");end=text.index(" audit_run_path=",start);text=text[:start]+text[end:]
  text=once(text,"'native_datum_audit',contract['native_audit_key']", "'native_datum_audit','native_kernel_return_audit',contract['native_audit_key']")
  text=once(text,' expected_old,prefix_record=expanded_old_report(baseline,contract,by)',' expected_old=baseline')
  text=text.replace('Old1032 route contract changed beyond reviewed absent-prefix expansion','Old1032 literal selected route contract changed')
  marker=" need(report['native_datum_audit']['all_owned_routes']==expected_old['native_datum_audit']['all_owned_routes'] and len(baseline['native_datum_audit']['all_owned_routes'])==327,'Old327 all-owner route gates changed')"
  text=once(text,marker,marker+"\n need(report['native_kernel_return_audit']['all_owned_routes']==baseline['native_kernel_return_audit']['all_owned_routes'] and len(baseline['native_kernel_return_audit']['all_owned_routes'])==409,'Old409 kernel-return owner gates changed')\n need(report['native_kernel_return_audit']['shared_owned_contract']==baseline['native_kernel_return_audit']['shared_owned_contract'] and report['native_kernel_return_audit']['shared_owned_gate_count']==2,'Old2 shared-owner contracts changed')")
  text=text.replace("'native_kernel_return_routes':","'native_finite_expansion_routes':").replace("'native_kernel_return_diagnostics':","'native_finite_expansion_diagnostics':").replace("'native_kernel_return_all_owned_routes':","'native_finite_expansion_all_owned_routes':").replace("'native_kernel_return_shared_owned_routes':","'native_finite_expansion_shared_owned_routes':").replace("'native_kernel_return_all_owned_contexts':","'native_finite_expansion_all_owned_contexts':")
  text=once(text,",'old_prefix_expansion_contract':prefix_record",'')
 if h=='seal_inputs.py':text=text.replace('Fifteen pending','Eleven pending')
 if h=='finalize_checkpoint.py':
  a=text.index('NOTE_SCOPE=');b=text.index('\ndef prepared',a)
  text=text[:a]+'''NOTE_SCOPE=('A complete all-index/all-finite-expansion kernel-transport Problem is encoded, '
 'generically checked and interpreted over actual scalar-section rows, including arbitrary '
 'finite lists and the empty list. Exact proof/problem numeral sections, every original '
 'source section and all valuation registers persist through the same reproductive datum '
 'and exact history. A separately labelled external assembly proves unique full Specification '
 'output from arbitrary accepted companion and expansion proofs, sharing one companion and '
 'one output across its clauses. This assembly is not one jointly encoded and checked '
 'Specification member. Exact inherited scalar/section/admission/history dependencies remain; '
 'input admission foundations, primitive realization coverage and scalar/logical foundations '
 'remain open. No old mathematical source, statement or proof is replaced.')
''' +text[b:]
  text=text.replace('pre_native_kernel_return_manifest','pre_native_finite_expansion_manifest').replace('native_kernel_return_checkpoint','native_finite_expansion_checkpoint').replace('fifteen-source','eleven-source')
  text=once(text,",'old_prefix_expansion_contract':c['old_prefix_expansion_contract'],'old_selected_route_records_preserved_in_baseline':1032,'old_expanded_exclusion_fields_strengthened':257",",'old_selected_route_records_preserved_in_baseline':1032,'old_selected_route_records_exact':1032,'preserved_old_native_datum_owner_gates':327,'preserved_old_native_kernel_return_owner_gates':409,'preserved_old_shared_owner_gates':2")
  text=once(text,"'new_internal_kernel_return_problem_schemas':2,'preserved_internal_unique_pair_problem_schemas':1", "'new_internal_finite_expansion_problem_schemas':1,'external_full_specification_assembly':True,'joint_encoded_specification_member':False,'preserved_internal_kernel_return_problem_schemas':2,'preserved_internal_unique_pair_problem_schemas':1")
  text=text.replace('native_kernel_return_context_diagnostics','native_finite_expansion_context_diagnostics')
 if h=='check_final_freshness.py':
  text=once(text,",'old_prefix_expansion_contract':c['old_prefix_expansion_contract'],'old_expanded_exclusion_fields_strengthened':257",",'old_selected_route_records_preserved_exactly':1032,'old_separate_owner_gates_preserved':{'native_datum':327,'native_kernel_return':409,'shared_with_old':2}")
  start=text.index(" 'scope':");end=text.index("}\n if a.apply",start)
  text=text[:start]+" 'scope':'Exact166 sources, fresh main/foundation reports and all52 bounded metadata outputs rechecked against frozen155. All old mathematical sources/compiled claims,1032 selected route records,327+409 separate owner gates and ledger semantics preserved. The complete finite-expansion clause is natively encoded, checked and reproduced; separately labelled external assembly gives unique full Specification output from accepted clauses. A joint encoded Specification member, primitive coverage and scalar foundations remain open.'"+text[end:]
 compile(text,str(W/h),'exec');(W/h).write_text(text)
plan={'status':'canonical166-evidence-passed-awaiting-checker-application','ready':False,'pending':['Independent final checker and application evidence','Fresh applied main/foundation audits'],
 'baseline_manifest':{'path':str((B/'manifest.json').relative_to(R)),'sha256':sha(B/'manifest.json')},'baseline_checkpoint_sha256':sha(R/'verification/work-native-kernel-return/completed-checkpoint.json'),
 'source_cohort':{'path':str((Q/'canonical-source-cohort.json').relative_to(R)),'sha256':sha(Q/'canonical-source-cohort.json')},
 'new_stage_targets':{r['stage']:r['target'] for r in cohort['new_source_records']},'new_source_sha256':{r['target']:r['sha256'] for r in cohort['new_source_records']},'new_modules':cohort['new_modules'],
 'existing_source_changes':['Concise.lean'],'old_mathematical_source_changes':[],
 'baseline_counts':{'sources':155,'owners':5926,'owned_theorems':4014,'public_theorems':3673,'full_local_graph':12569,'selected_route_records':1032,'additional_datum_owner_gates':327,'additional_kernel_return_owner_gates':409,'shared_old_owner_gates':2,'stages':141,'tops':44},
 'final_counts':{'sources':166,'stages':152,'tops':45,'application_writes':27,'finalizer_outputs':52,'owners':6119,'owned_theorems':4121,'public_theorems':3772,'local_graph':12762,'new_owners':193,'shared_owners':0,'foundation':None,'routes':None},
 'preservation':{'old_raw_type_body_universe_kind_owner_axiom_exact':5926,'old_full_local_rows_exact':12569,'old_selected_routes_exact':1032,'old_datum_owner_gates_exact':327,'old_kernel_owner_gates_exact':409,'old_shared_owner_gates_exact':2,'ledger_semantic_records':695,'whole':35,'components':136,'corrections':3},
 'mutation_scope':{'ledger':['verification_report_sha256','verification_audit_started_utc'],'old_stages':'Preserve all141 original records/claims/sourcebytes; update only current report pointers.','old_tops':'Preserve44 source maps/claims; append current report as historical and add a scoped finite-expansion integration note.','docs':'Archive previous155 summary; update explicitly current figures and O05/O07/O10.','originals':'Raw1830 retained including metadata drift; strict1823 nonmetadata and461 copiedDrk rehashed.'},
 'mathematical_scope':'One complete all-index/all-finite-expansion conditional kernel-transport Problem is encoded, checked and reproduced. Separately labelled W1 externally assembles full unique Specification output from arbitrary accepted clauses and one shared companion; no jointly encoded Specification member.',
 'open_scope':['One full shared-witness/output checked native Specification','Input kernel/unit-phase/unit-direction admission foundations','Primitive-realization coverage and uniqueness','Scalar/logical/section/trusted-kernel foundations'],
 'main_writes':False,'goal_status':'active'}
(D/'metadata-finalization-plan-canonical-fixed.json').write_text(dump(plan))
contract=read(OLD/'workflow-contract.json')
contract.update(ready=False,pending=plan['pending'],baseline_manifest_sha256=sha(B/'manifest.json'),source_cohort=plan['source_cohort'],source_plan={'path':str((D/'metadata-finalization-plan-canonical-fixed.json').relative_to(R)),'sha256':sha(D/'metadata-finalization-plan-canonical-fixed.json')},new_stage_targets=plan['new_stage_targets'],expected_source_count=166,expected_stage_count=152,expected_current_links=45,expected_application_writes=27,native_audit_key='native_finite_expansion_audit')
for k in ['application_inputs_sha256','application_review_sha256','application_result','canonical_graph','canonical_axioms','canonical_census','canonical_audit_run','canonical_audit_inputs','old_preservation','old_raw_comparison','old_raw_comparison_run','old_raw_comparison_inputs','checker_contract','ready_top']:contract[k]=None
for k in ['canonical_shared_axioms','old_prefix_expansion_contract']:contract.pop(k,None)
contract['package_manifests']=[];contract['canonical_run_expectations']=[];contract['preservation_expectations']=[]
contract['baseline_workflow_helpers']={str((OLD/h).relative_to(R)):sha(OLD/h) for h in helpers}
contract['execution_boundary']='Unready contract. Canonical evidence is passed; exact checker/application and fresh actual main/foundation evidence remains required before sealing.'
(W/'workflow-contract-canonical-fixed.json').write_text(dump(contract))
print(dump({'status':'prepared-unready','plan_sha256':sha(D/'metadata-finalization-plan-canonical-fixed.json'),'helpers':[h for h in helpers if (W/h).exists()]}))
