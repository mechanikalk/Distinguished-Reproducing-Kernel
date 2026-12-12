from pathlib import Path
from copy import deepcopy
import ast,hashlib,json,importlib.util
D=Path(__file__).resolve().parent;N=D.parents[1];R=N.parents[1];C=N/'checker';B=R/'verification/native-datum-clauses-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());same=lambda a,b:ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False)
old=ast.parse((B/'scripts/check_concise.py').read_text());new=ast.parse((C/'check_concise.py').read_text());restored=deepcopy(new)
oldf={n.name:n for n in old.body if isinstance(n,ast.FunctionDef)};newf={n.name:n for n in new.body if isinstance(n,ast.FunctionDef)}
assert newf.keys()-oldf.keys()=={'native_datum_specs','native_datum_audit'} and not oldf.keys()-newf.keys()
for name in oldf:
 if name not in {'audit','geometric_construction_audit'}:assert same(oldf[name],newf[name]),name
additions={n.targets[0].id for n in new.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id.startswith('NATIVE_DATUM_')}
assert additions=={'NATIVE_DATUM_ROUTE_SPECS','NATIVE_DATUM_OWNED','NATIVE_DATUM_OWNED_GATES','NATIVE_DATUM_CENSUS','NATIVE_DATUM_IMPORTED_EVIDENCE','NATIVE_DATUM_SCOPE','NATIVE_DATUM_CORE_PUBLIC_THEOREMS','NATIVE_DATUM_CORE_MODULES'}
restored.body=[n for n in restored.body if not (isinstance(n,ast.FunctionDef) and n.name in {'native_datum_specs','native_datum_audit'}) and not (isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in additions)]
removed=[]
class Restore(ast.NodeTransformer):
 def visit_FunctionDef(self,node):
  if node.name=='audit':
   first=node.body.pop(0);assert isinstance(first,ast.If) and ast.unparse(first.test)=='NATIVE_DATUM_CORE_PUBLIC_THEOREMS is None';removed.append('unsealed-guard')
   clean=[]
   for child in node.body:
    if isinstance(child,ast.Assign) and len(child.targets)==1 and isinstance(child.targets[0],ast.Subscript) and isinstance(child.targets[0].value,ast.Name) and child.targets[0].value.id=='result' and isinstance(child.targets[0].slice,ast.Constant) and child.targets[0].slice.value in {'native_datum_audit','native_datum_core_public_ownership'}:
     removed.append(child.targets[0].slice.value)
    else:clean.append(child)
   node.body=clean
  if node.name=='geometric_construction_audit':
   clean=[]
   for child in node.body:
    if isinstance(child,ast.For) and 'native_datum_specs(by_name)' in ast.unparse(child.iter):removed.append('geometry-hook')
    else:clean.append(child)
   node.body=clean
  return self.generic_visit(node)
 def visit_BoolOp(self,node):
  node=self.generic_visit(node)
  if isinstance(node.op,ast.Or):
   kept=[]
   for v in node.values:
    names={n.id for n in ast.walk(v) if isinstance(n,ast.Name)}
    if names&{'NATIVE_DATUM_CORE_PUBLIC_THEOREMS','NATIVE_DATUM_CORE_MODULES'}:removed.append('core-owner-extension')
    else:kept.append(v)
   node.values=kept
   if len(kept)==1:return kept[0]
  return node
restored=Restore().visit(restored)
assert sorted(removed)==sorted(['unsealed-guard','native_datum_audit','native_datum_core_public_ownership','geometry-hook']+['core-owner-extension']*3),removed
maintained={'FINAL_SOURCE_COHORT','KERNEL_PAIRING_CENSUS','NATIVE_GEOMETRY_CENSUS'}
oldassign={n.targets[0].id:n for n in old.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
cohort=read(N/'canonical-source-cohort.json');census=read(N/'canonical-audit/census.json');wanted_census={k:census[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};wanted_census['source_count']=140
for i,n in enumerate(restored.body):
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in maintained:
  value=ast.literal_eval(n.value)
  assert value==(sorted(cohort['sources']) if n.targets[0].id=='FINAL_SOURCE_COHORT' else wanted_census)
  restored.body[i]=deepcopy(oldassign[n.targets[0].id])
assert same(old,restored),'Old checker AST contains an unexplained difference' 
fo=ast.parse((B/'scripts/check_foundation_core.py').read_text());fn=ast.parse((C/'check_foundation_core.py').read_text());mods=[]
for a,b in zip(fo.body,fn.body):
 if isinstance(a,ast.Assign) and isinstance(a.targets[0],ast.Name) and a.targets[0].id=='MODULES':
  mods=ast.literal_eval(b.value);assert mods==ast.literal_eval(a.value)+['Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore']
 else:assert same(a,b)
assert len(fo.body)==len(fn.body) and len(mods)==18
spec=importlib.util.spec_from_file_location('independent_unsealed_datum_checker',C/'check_concise.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
# Replay only existing pure route functions; this never runs the main audit.
baseline=read(B/'verification/concise-audit.json');oldraw={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json')};fresh=read(N/'canonical-audit/owned-axioms.json');freshby={r['name']:r for r in fresh['rows']};rows=[]
for row in read(N/'canonical-audit/local-references-raw.json'):
 if row['name'] in freshby:
  f=freshby[row['name']];assert f['equal'] and f['builtin_axioms']==f['memoized_axioms'];rows.append(dict(row,axioms=f['builtin_axioms'],axioms_audited=True))
 else:
  previous=oldraw[row['name']];assert all(previous[k]==v for k,v in row.items());rows.append(dict(row,axioms=previous['axioms'],axioms_audited=previous['axioms_audited']))
replayed={}
for key in ['certificate_route_audit','geometric_construction_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:replayed[key]=getattr(m,key)(rows)
g=replayed['geometric_construction_audit']
for key in ['domain_frame_audit','scope_frame_bisector_audit']:replayed[key]=getattr(m,key)(rows,g)
replayed['calibration_bisector_audit']=m.calibration_bisector_audit(rows,g,read(B/'verification/concise-completeness-type-axioms.json'))
for key in ['incidence_validity_audit','kernel_pairing_audit','native_geometry_audit']:replayed[key]=getattr(m,key)(rows,g,cohort['sources'])
def route_rows(x,path=()):
 if isinstance(x,dict):
  if 'local_dependency_count' in x and 'required_present' in x:yield path,x
  for k,v in x.items():yield from route_rows(v,path+(k,))
 elif isinstance(x,list):
  for k,v in enumerate(x):yield from route_rows(v,path+(k,))
replayed['native_datum_audit']=m.native_datum_audit(rows,g,cohort['sources'])
a=dict(route_rows(baseline));b=dict(route_rows(replayed));assert len(a)==819 and len(b)==930 and all(b[p]==row for p,row in a.items())
nd=replayed['native_datum_audit'];assert len(g['routes'])==393 and nd['route_count']==47 and nd['diagnostic_route_count']==17 and nd['all_owned_route_count']==327
assert sum(bool(row['diagnostic_suppliers_reached']) for row in nd['all_owned_routes'].values())==19
assert len(m.NATIVE_DATUM_CORE_PUBLIC_THEOREMS)==43
contract=read(C/'native-datum-final-contract.json');assert contract['status']=='sealed-canonical-contract' and contract['sources_sha256']==cohort['sources']
for p,h in contract['inputs_sha256'].items():assert sha(N/p)==h,p
assert contract['template_sha256']==sha(C/'native-datum-audit-template.pyfrag')
assert m.NATIVE_DATUM_OWNED==contract['new_owned_contract'] and m.NATIVE_DATUM_OWNED_GATES==contract['all_owned_route_gates']
assert m.NATIVE_DATUM_ROUTE_SPECS==contract['route_specs'] and m.NATIVE_DATUM_CENSUS==contract['census']==wanted_census
assert len(m.NATIVE_DATUM_OWNED)==len(freshby)==327 and set(m.NATIVE_DATUM_OWNED)==set(freshby)
assert all(spec['axioms']==sorted(freshby[n]['builtin_axioms']) and spec['module']==freshby[n]['module'] and spec['kind']==freshby[n]['kind'] for n,spec in m.NATIVE_DATUM_OWNED.items())
# Final negative-case preflight is additionally required; fields are checked below once emitted.
pre=read(C/'final-preflight.json')
assert pre['status']=='passed-private-sealed140-checker-preflight' and pre['sealed'] and not pre['main_applied']
assert pre['checker_sha256']==sha(C/'check_concise.py') and pre['foundation_checker_sha256']==sha(C/'check_foundation_core.py') and pre['contract_sha256']==sha(C/'native-datum-final-contract.json')
assert pre['canonical_graph_sha256']==sha(N/'canonical-audit/local-references-raw.json') and pre['fresh_owned_axioms_sha256']==sha(N/'canonical-audit/owned-axioms.json')
assert pre['native_datum_audit']==nd and pre['old_route_records_preserved']==819 and pre['recursive_route_records']==930
assert pre['old_guard_changes']==pre['old_dependency_count_changes']==[]
assert len(pre['negative_cases'])==len({x['case'] for x in pre['negative_cases']})==12 and all(x['rejected'] and x['reason'] for x in pre['negative_cases'])
assert not pre['fresh_old_axiom_queries_claimed'] and not pre['full_main_axiom_audit_claimed']
assert pre['expected_fresh_foundation']=={'modules':18,'declarations':1215,'theorems':430}
assert pre['new_core_public_theorems']==43 and pre['expected_main_core_public_theorems']==497
# Full imported requirements remain in the frozen evidence; local omissions are reported.
full=read(R/'verification/native-datum-clauses-canonical-checkpoint/full-route-specs.json')
local_names={r['name'] for r in rows}
for n,v in contract['route_specs'].items():
 f=full[n]
 assert v['required']==[x for x in f['required'] if x in local_names]
 assert v['direct_body']==[x for x in f['direct_body'] if x in local_names]
 assert v['external_required']==f['external_required']
 assert set(v['forbidden_prefixes'])|set(v['forbidden_prefixes_without_local_vertices'])==set(f['forbidden_prefixes'])
 assert all(not any(x.startswith(prefix) for x in local_names) for prefix in v['forbidden_prefixes_without_local_vertices'])


paths=[C/'prepare_checker.py',C/'seal_contract.py',C/'preflight_checker.py',C/'native-datum-audit-template.pyfrag',C/'check_concise.py',C/'check_foundation_core.py',C/'final-preflight.json',C/'native-datum-final-contract.json',B/'manifest.json',B/'scripts/check_concise.py',B/'scripts/check_foundation_core.py',B/'verification/concise-audit.json',B/'verification/concise-dependencies-raw.json',Path(__file__)]
o={'status':'passed','unresolved':[],'scope':'Independent exact bounded AST restoration, current canonical metadata/AX binding, complete819 old route replay and64 new selected/327 all-owner route replay. No duplicate Lean or main audit.','ready_for_main_application':True,'reviewed_checker_sha256':sha(C/'check_concise.py'),'reviewed_foundation_checker_sha256':sha(C/'check_foundation_core.py'),'reviewed_contract_sha256':sha(C/'native-datum-final-contract.json'),'reviewed_files':{str(p.relative_to(R)):sha(p) for p in paths},'old_route_records_replayed':819,'old_route_records_exact':True,'all_report_route_records_replayed':930,'new_ordinary_routes':47,'new_selected_context_diagnostics':17,'new_all_owned_gates':327,'new_all_owned_context_diagnostics':19,'old_full_ast_restored_after_exact_insertions_and_three_census_updates':True,'foundation_delta':'Four exact module additions only; every other AST node preserved.','actual_new_owned_axiom_queries':327,'old_axiom_rows_reused':5192,'full_main_axiom_audit_claimed':False,'core_policy':'Separate exact canonical module/public-theorem owners; retains all prior legacy-prefix/native-geometry policy.','negative_cases_rejected':12,'localization_boundary':'Imported-only requirements and exclusions retain authoritative full-graph evidence; missing local prefix vertices are reported and fail closed if present later.','main_files_written':False,'original_files_written':False}
(D/'final-independent-review.json').write_text(json.dumps(o,indent=2)+'\n');print('final review',sha(D/'final-independent-review.json'))
