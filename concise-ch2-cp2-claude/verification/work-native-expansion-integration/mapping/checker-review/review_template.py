from pathlib import Path
import ast,hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');T=R/'verification/work-native-expansion-integration';K=T/'checker';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
base=ast.parse((K/'baseline/check_concise.py').read_text());new=ast.parse((K/'check_concise.unsealed.py').read_text())
oldf={x.name:x for x in base.body if isinstance(x,ast.FunctionDef)};newf={x.name:x for x in new.body if isinstance(x,ast.FunctionDef)}
assert newf.keys()-oldf.keys()=={'native_finite_expansion_specs','native_finite_expansion_audit'}
assert not oldf.keys()-newf.keys()
for name in oldf.keys()-{'audit','geometric_construction_audit'}:assert ast.dump(oldf[name])==ast.dump(newf[name]),name
class RemoveExtension(ast.NodeTransformer):
 def visit_BoolOp(self,node):
  node=self.generic_visit(node)
  node.values=[v for v in node.values if not (isinstance(v,ast.Compare) and any(isinstance(n,ast.Name) and n.id in {'NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS','NATIVE_FINITE_EXPANSION_CORE_MODULES'} for n in ast.walk(v)))]
  return node.values[0] if len(node.values)==1 else node
 def visit_If(self,node):
  if ast.unparse(node.test)=='NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS is None':return None
  return self.generic_visit(node)
 def visit_Assign(self,node):
  if len(node.targets)==1 and isinstance(node.targets[0],ast.Subscript) and isinstance(node.targets[0].slice,ast.Constant) and node.targets[0].slice.value in {'native_finite_expansion_audit','native_finite_expansion_core_public_ownership'}:return None
  return self.generic_visit(node)
 def visit_For(self,node):
  if 'native_finite_expansion_specs(by_name)' in ast.unparse(node.iter):return None
  return self.generic_visit(node)
for name in ['audit','geometric_construction_audit']:
 transformed=RemoveExtension().visit(newf[name]);assert ast.dump(transformed)==ast.dump(oldf[name]),name
oldc={n.targets[0].id:ast.dump(n.value) for n in base.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
newc={n.targets[0].id:ast.dump(n.value) for n in new.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
assert all(newc[k]==v for k,v in oldc.items())
f0=ast.parse((K/'baseline/check_foundation_core.py').read_text());f1=ast.parse((K/'check_foundation_core.py').read_text())
a0={n.targets[0].id:n for n in f0.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)};a1={n.targets[0].id:n for n in f1.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
assert ast.literal_eval(a1['MODULES'].value)==ast.literal_eval(a0['MODULES'].value)+['Concise.NativeAdjointKernelCore','Concise.NativeFiniteSumCore','Concise.NativeExpansionCore','Concise.NativeFiniteSumCodecs']
f1.body=[a0['MODULES'] if n is a1['MODULES'] else n for n in f1.body];assert ast.dump(f0)==ast.dump(f1)
pre=read(K/'canonical-data-preflight.json');assert pre['status']=='passed-canonical166-data-preflight' and pre['checker_sha256']==sha(K/'check_concise.unsealed.py')
assert pre['old_route_records_preserved']==1032 and pre['old_native_datum_owner_gates_preserved']==327 and pre['old_native_kernel_owner_gates_preserved']==409
assert pre['expanded_old_forbidden_field_updates']==0 and pre['old_guard_changes']==[] and pre['old_dependency_count_changes']==[]
assert len(pre['negative_cases'])==19 and all(x['rejected'] for x in pre['negative_cases'])
assert (pre['recursive_route_records'],pre['geometry_route_count'],pre['all_owned_gates_separately_enforced'])==(1119,455,193)
r={'status':'passed-independent166-checker-template-review','unresolved':[],
 'reviewed_sha256':{n:sha(K/n) for n in ['prepare_checker.py','native-finite-expansion-audit-template.pyfrag','preflight_candidate.py','check_concise.unsealed.py','check_foundation_core.py']},
 'review_helper_sha256':sha(Path(__file__)),'canonical_preflight_sha256':sha(K/'canonical-data-preflight.json'),
 'old_function_asts_restored_by_exact_additive_hook_removal':True,'old_unsealed_constants_exact':True,'foundation_only_four_module_appends':True,
 'old_route_records_replayed':1032,'old_separate_owner_gates':[327,409],'old_policy_changes':[],
 'reviewed_new_policy':['Exact193 module/name/kind/AX owner census plus no shared owners at the canonical preflight','Four core modules use actual owner identity and empty AX; no namespace conflation','TYPE and BODY transitive closures and direct BODY requirements retained','Complete historical supplier exclusion inventory, exact named context intersections and fixed-provider exclusions enforced','Actual fixed supplier reporting remains distinct from monitored exceptions','W external assembly is explicitly labelled on owner and selected-route results','No historical context diagnostic is duplicated as an ordinary exclusion-only geometry route'],
 'evidence_scope':'Independent static AST/source policy review plus inspection of existing canonical metadata preflight and19 corruption rejections. No duplicate Lean audit or main writes. Final sealer and concrete checker binding require a separate review.',
 'ready_for_main_application':False,'main_files_written':False,'original_files_written':False}
(D/'template-independent-review.json').write_text(json.dumps(r,indent=2)+'\n');print(sha(D/'template-independent-review.json'))
