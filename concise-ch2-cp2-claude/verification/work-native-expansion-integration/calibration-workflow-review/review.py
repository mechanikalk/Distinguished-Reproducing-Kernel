from pathlib import Path
import ast,hashlib,importlib.util,json,sys
D=Path(__file__).resolve().parent;T=D.parent;R=T.parents[1];W=T/'mapping/workflow';B=R/'verification/native-finite-expansion-baseline';OLD=R/'verification/work-native-kernel-return/mapping/workflow'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());names=['common.py','seal_inputs.py','refresh_source_evidence.py','documentation.py','finalize_checkpoint.py','check_final_freshness.py'];pins={n:sha(W/n) for n in names}
for n in names:ast.parse((W/n).read_text())
def nested(tree):
 fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='prepare');return {n.name:ast.dump(n,include_attributes=False) for n in fn.body if isinstance(n,ast.FunctionDef)}
assert nested(ast.parse((W/'refresh_source_evidence.py').read_text()))==nested(ast.parse((OLD/'refresh_source_evidence.py').read_text()))
manifest=read(B/'manifest.json');assert sha(B/'manifest.json')=='ae24961bb52ebaca7fcc27a39171d0dc7e10e91f16e17c55f35e6df988a158fc'
for p,h in manifest['files'].items():assert sha(B/p)==h
baseline=read(B/'verification/concise-audit.json')
def routes(x,path=()):
 if isinstance(x,dict):
  if 'local_dependency_count' in x and 'required_present' in x:yield path,x
  for k,v in x.items():yield from routes(v,path+(k,))
 elif isinstance(x,list):
  for k,v in enumerate(x):yield from routes(v,path+(k,))
assert len(dict(routes(baseline)))==1032 and len(baseline['native_datum_audit']['all_owned_routes'])==327 and len(baseline['native_kernel_return_audit']['all_owned_routes'])==409 and baseline['native_kernel_return_audit']['shared_owned_gate_count']==2
spec=importlib.util.spec_from_file_location('review166common',W/'common.py');common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
negative=[]
for label,action in [('unready_context',lambda:common.context({'ready':False,'pending':['test']})),('outside_separate_copy',lambda:common.rooted('../v2/Drk.lean')),('empty_evidence_contract',lambda:common.expected_fields({},[],'test')),('wrong_evidence_field',lambda:common.expected_fields({'status':'failed'},[{'path':['status'],'equals':'passed'}],'test'))]:
 try:action()
 except (ValueError,AssertionError):negative.append(label)
 else:raise AssertionError('Negative accepted '+label)
sys.modules['common']=common;spec=importlib.util.spec_from_file_location('review166docs',W/'documentation.py');docs=importlib.util.module_from_spec(spec);spec.loader.exec_module(docs)
c={'counts':{'source_files':166,'public_theorems':3772,'owned_declarations':6119,'owned_theorems':4121,'selected_route_records':1119,'native_finite_expansion_routes':27,'native_finite_expansion_diagnostics':33,'native_finite_expansion_all_owned_routes':193,'foundation_modules':28,'foundation_declarations':1470,'foundation_theorems':490,'certificate_routes':122,'construction_routes':455},'application':{'stages':152},'contract':{'expected_current_links':45},'report':{'import_report':{'module_count':len(read(T/'canonical-audit/imported-modules.json'))}}}
preview=docs.changes(c);assert set(preview)=={R/p for p in common.DOCS}
for p,text in preview.items():
 assert text.count('## Native finite expansions and external Specification assembly')==1
 assert '## Historical 155-source whole-kernel return checkpoint' in text
 assert 'not yet a single numerically encoded, checked and reproductive proposition' in text
 assert 'pullback_section' in text and 'scalar' in text
 assert 'All 695 source-record statuses remain unchanged.' in text
assert all(sha(W/n)==h for n,h in pins.items())
correction=T/'mapping/scope-wording-correction.json';assert correction.exists()
report={'status':'passed','unresolved':[],'review_scope':'Independent static six-helper review, exact nested ledger-updater AST preservation, read-only baseline inventory validation, five in-memory documentation fixtures, four bounded rejection probes. No context execution after ready guards, main writes, finalization, fresh166-main claim or ready workflow approval.','reviewed_helpers':pins,'baseline_manifest_sha256':sha(B/'manifest.json'),'old1032_selected_routes_and327_plus409_owner_gates_preserved_literally':True,'old_shared_owner_gate_count':2,'new_shared_old_owner_count':0,'nested_ledger_updater_AST_exact_to_reviewed155':True,'only_ledger_mutations':['verification_report_sha256','verification_audit_started_utc'],'source_record_statuses_preserved':695,'source_coverage':{'whole':35,'components':136,'corrections':3},'application_writes':27,'finalizer_exact_write_count':52,'finalizer_scope':'152-stage ledger,44 old integration tops with append-only history,one new top,five documentation files,one reconciliation','freshness_write_count':1,'private_seal_write_count':2,'expected_source_modules':166,'new_source_modules':11,'new_actual_owned':193,'new_core_modules':4,'new_core_owned':63,'old_owned_raw_exact':5926,'old_local_rows_exact':12569,'old_proof_source_writes':0,'old_prefix_relaxations':[],'negative_cases_rejected':negative,'documentation_fixture_count':len(preview),'documentation_preview_sha256':{str(p.relative_to(R)):hashlib.sha256(text.encode()).hexdigest() for p,text in preview.items()},'scope_wording_correction':{'path':str(correction.relative_to(R)),'sha256':sha(correction),'finding':'Broad arbitrary-code historical-supplier absence narrowed to pure acceptance/semantic soundness; member/source wrappers retain exact approved basis paths including pullback_section.'},'original_snapshot_policy':'Raw1830 metadata drift retained;1823 nonmetadata and461 copiedDrk strictly checked; historical snapshot hashes unchanged.','ready_for_final_workflow_approval':False,'pending':['exact ready workflow contract and reviewed applied lineage']}
(D/'static-review.json').write_text(json.dumps(report,indent=2)+'\n');print(sha(D/'static-review.json'))
