from pathlib import Path
from copy import deepcopy
import ast,json,hashlib,os
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=Y/'mapping';C=Y/'checker';B=R/'verification/native-kernel-return-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
contract=read(C/'native-kernel-return-final-contract.json');pre=read(C/'final-preflight.json');assert contract['status']=='sealed-canonical-contract' and pre['status']=='passed-sealed155-checker-preflight' and pre['sealed']
assert pre['checker_sha256']==sha(C/'check_concise.py') and pre['foundation_checker_sha256']==sha(C/'check_foundation_core.py') and pre['contract_sha256']==sha(C/'native-kernel-return-final-contract.json')
assert len(pre['negative_cases'])==15 and all(x['rejected'] for x in pre['negative_cases'])
for p,h in contract['inputs_sha256'].items():assert sha(Y/p)==h,p
old=ast.parse((B/'scripts/check_concise.py').read_text());new=ast.parse((C/'check_concise.py').read_text());functions=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}
o,n=functions(old),functions(new);assert set(n)-set(o)=={'native_kernel_return_specs','native_kernel_return_audit'}
assert {k for k in o if ast.dump(o[k])!=ast.dump(n[k])}=={'audit','geometric_construction_audit'}
def is_native(x):return isinstance(x,ast.Name) and x.id.startswith('NATIVE_KERNEL_RETURN_')
class RemoveNewHooks(ast.NodeTransformer):
 def visit_Assign(self,x):
  if any(isinstance(t,ast.Subscript) and isinstance(t.value,ast.Name) and t.value.id=='result' and isinstance(t.slice,ast.Constant) and t.slice.value in {'native_kernel_return_audit','native_kernel_return_core_public_ownership'} for t in x.targets):return None
  return self.generic_visit(x)
 def visit_If(self,x):
  if isinstance(x.test,ast.Compare) and is_native(x.test.left):return None
  return self.generic_visit(x)
 def visit_BoolOp(self,x):
  x=self.generic_visit(x);x.values=[v for v in x.values if not (isinstance(v,ast.Compare) and any(is_native(q) for q in ast.walk(v)))];return x.values[0] if len(x.values)==1 else x
 def visit_For(self,x):
  if isinstance(x.iter,ast.Call) and isinstance(x.iter.func,ast.Attribute) and isinstance(x.iter.func.value,ast.Call) and isinstance(x.iter.func.value.func,ast.Name) and x.iter.func.value.func.id=='native_kernel_return_specs':return None
  return self.generic_visit(x)
for k in ['audit','geometric_construction_audit']:assert ast.dump(RemoveNewHooks().visit(deepcopy(n[k])))==ast.dump(o[k]),k
assign=lambda t:{x.targets[0].id:x for x in t.body if isinstance(x,ast.Assign) and isinstance(x.targets[0],ast.Name)}
a,b=assign(old),assign(new);changed={k for k in a if ast.dump(a[k].value)!=ast.dump(b[k].value)};assert changed=={'FINAL_SOURCE_COHORT','KERNEL_PAIRING_CENSUS','NATIVE_GEOMETRY_CENSUS','NATIVE_DATUM_CENSUS'}
assert ast.literal_eval(b['FINAL_SOURCE_COHORT'].value)==sorted(contract['sources_sha256'])
for k in changed-{'FINAL_SOURCE_COHORT'}:assert ast.literal_eval(b[k].value)==contract['census']
fo=ast.parse((B/'scripts/check_foundation_core.py').read_text());fn=ast.parse((C/'check_foundation_core.py').read_text());assert {k:ast.dump(v) for k,v in functions(fo).items()}=={k:ast.dump(v) for k,v in functions(fn).items()}
fa,fb=assign(fo),assign(fn);assert {k for k in fa if ast.dump(fa[k].value)!=ast.dump(fb[k].value)}=={'MODULES'}
om,nm=ast.literal_eval(fa['MODULES'].value),ast.literal_eval(fb['MODULES'].value);assert nm[:len(om)]==om and len(nm)==24 and set(nm)-set(om)==set(ast.literal_eval(b['NATIVE_KERNEL_RETURN_CORE_MODULES'].value))
assert (pre['old_route_records_preserved'],pre['old_native_datum_owner_gates_preserved'],pre['expanded_old_forbidden_field_updates'],pre['recursive_route_records'],pre['all_owned_gates_separately_enforced'])==(930,327,257,1032,409)
assert pre['geometry_route_count']==428 and pre['actual_fresh_new_axiom_rows']==407 and pre['fresh_shared_old_axiom_rows']==2 and pre['expected_fresh_foundation']=={'modules':24,'declarations':1407,'theorems':471}
assert pre['old_guard_changes']==[] and pre['old_dependency_count_changes']==[] and not pre['full_main_axiom_audit_claimed']
assert contract['old_prefix_expansion_contract_sha256']==sha(C/'old-prefix-expansion-contract.json')=='a68568143585d4ca6ceac1565d61faf6cf6664ea54f09a80242cfe83d90a9bdf'
assert len(contract['new_owned_contract'])==407 and len(contract['shared_owned_contract'])==2 and len(contract['all_owned_route_gates'])==409 and len(contract['route_specs'])==67
assert len(contract['fixed_suppliers'])==17 and len(contract['historical_suppliers'])==293
assert read(D/'canonical-routes-aggregate-independent-review.json')['status']=='passed'
previous=(C/'before-fixed-report/native-kernel-return-audit-template.pyfrag').read_text();current=(C/'native-kernel-return-audit-template.pyfrag').read_text()
# Only the selected-route output field changes; all gate conditions remain literal.
old_field='            "fixed_suppliers_reached": sorted(fixed),\n'
new_field='            "fixed_suppliers_reached": sorted(fixed_suppliers & reached),\n            "fixed_suppliers_monitored_expected": sorted(fixed),\n'
assert previous.count(old_field)==1 and current==previous.replace(old_field,new_field)
full=read(R/'verification/native-kernel-return-canonical-checkpoint/routes.json')['routes']
reported={**pre['native_kernel_return_audit']['routes'],**pre['native_kernel_return_audit']['diagnostics']}
assert len(reported)==len(full)==67
for r in full:
 n=r['root'];assert reported[n]['fixed_suppliers_reached']==r['fixed_suppliers_reached']
 assert reported[n]['fixed_suppliers_monitored_expected']==sorted(contract['route_specs'][n].get('fixed_suppliers_expected_present',[]))

files=[C/f for f in ['check_concise.py','check_foundation_core.py','native-kernel-return-audit-template.pyfrag','prepare_checker.py','seal_contract.py','preflight_candidate.py','native-kernel-return-final-contract.json','final-preflight.json','old-prefix-expansion-contract.json','canonical-data-preflight.json','count-accounting.json','fixed-supplier-report-correction.json']]
review={'status':'passed','unresolved':[],'ready_for_main_application':True,'reviewed_checker_sha256':sha(C/'check_concise.py'),'reviewed_foundation_checker_sha256':sha(C/'check_foundation_core.py'),'old_route_records_replayed':930,'old_native_datum_owner_gates_replayed':327,'reviewed_files':{str(p.relative_to(R)):sha(p) for p in files},'independent_AST_checks':{'all_old_functions_exact_after_removing_only_reviewed_additive_hooks':True,'old_constant_changes_only':sorted(changed),'all_old_route_tables_unchanged':True,'foundation_all_functions_exact':True,'foundation_exact_six_added_modules':True},'canonical_evidence_reviews':[{'path':str((D/f).relative_to(R)),'sha256':sha(D/f)} for f in ['canonical-independent-review.json','canonical-routes-aggregate-independent-review.json','prototype-overlap-classification.json']],'reporting_correction':{'prior_review_sha256':sha(D/'checker-review/final-independent-review-v1.json'),'actual_fixed_hits_equal_full_imported_evidence_for_all67':True,'monitored_expected_reported_separately':True,'gate_changes':[]},'route_boundary':{'old_frozen_selected_records':930,'old_frozen_owner_gates':327,'automatic_additive_absent_fields':257,'added_names':['Concise.NativeCompanionCore.first.eq_1','Concise.NativeCompanionCore.second.eq_1'],'removed_exclusions':[],'changed_required_references_or_dependency_counts':[],'new_selected_distinct_roots':67,'ordinary_roots':35,'context_diagnostics':32,'new_selected_record_count_with_geometry_duplication':102,'total_selected_records':1032,'separate_policy_gates':409,'shared_existing_old_gates':2},'validation_scope':'Independent AST reconstruction, exact input/report hash binding and source review of sealed policy/lineage guards; author actual canonical preflight and15 rejected corruptions are pinned. Independent full imported407+2 AX/409 owner/67 route/raw preservation Python replay is in the bound reviews. No duplicate Lean or full main/foundation audit claimed.','remaining_required':['Separately reviewed concrete35-write application','Fresh complete main and isolated foundation audits','Guarded metadata finalization and independent final-state review'],'main_writes':False}
out=D/'checker-review/final-independent-review.json';out.write_text(json.dumps(review,indent=2)+'\n');print(sha(out))
