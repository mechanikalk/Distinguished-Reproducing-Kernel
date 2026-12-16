from pathlib import Path
from copy import deepcopy
import ast,hashlib,json,importlib.util
D=Path(__file__).resolve().parent;N=D.parents[1];R=N.parents[1];C=N/'checker';B=R/'verification/native-datum-clauses-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());same=lambda a,b:ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False)
old=ast.parse((B/'scripts/check_concise.py').read_text());new=ast.parse((C/'check_concise.unsealed.py').read_text());restored=deepcopy(new)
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
assert same(old,restored),'Old checker AST contains an unexplained difference'
fo=ast.parse((B/'scripts/check_foundation_core.py').read_text());fn=ast.parse((C/'check_foundation_core.py').read_text());mods=[]
for a,b in zip(fo.body,fn.body):
 if isinstance(a,ast.Assign) and isinstance(a.targets[0],ast.Name) and a.targets[0].id=='MODULES':
  mods=ast.literal_eval(b.value);assert mods==ast.literal_eval(a.value)+['Concise.NativeIdealCore','Concise.NativeUniquePairCore','Concise.NativeUniquePairCodecs','Concise.NativeCompanionCore']
 else:assert same(a,b)
assert len(fo.body)==len(fn.body) and len(mods)==18
spec=importlib.util.spec_from_file_location('independent_unsealed_datum_checker',C/'check_concise.unsealed.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
for action in [lambda:m.native_datum_specs({}),lambda:m.native_datum_audit([],{},{}),lambda:m.audit({},None)]:
 try:action();raise AssertionError('Unsealed entry unexpectedly proceeded')
 except m.AuditError as e:assert 'unsealed' in str(e)
# Replay only existing pure route functions; this never runs the main audit.
m.NATIVE_DATUM_ROUTE_SPECS={};rows=read(B/'verification/concise-dependencies-raw.json');baseline=read(B/'verification/concise-audit.json');replayed={}
for key in ['certificate_route_audit','geometric_construction_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:replayed[key]=getattr(m,key)(rows)
g=replayed['geometric_construction_audit']
for key in ['domain_frame_audit','scope_frame_bisector_audit']:replayed[key]=getattr(m,key)(rows,g)
replayed['calibration_bisector_audit']=m.calibration_bisector_audit(rows,g,read(B/'verification/concise-completeness-type-axioms.json'))
for key in ['incidence_validity_audit','kernel_pairing_audit','native_geometry_audit']:replayed[key]=getattr(m,key)(rows,g,baseline['source_sha256'])
def route_rows(x,path=()):
 if isinstance(x,dict):
  if 'local_dependency_count' in x and 'required_present' in x:yield path,x
  for k,v in x.items():yield from route_rows(v,path+(k,))
 elif isinstance(x,list):
  for k,v in enumerate(x):yield from route_rows(v,path+(k,))
a=dict(route_rows(baseline));b=dict(route_rows(replayed));assert len(a)==len(b)==819 and a==b
paths=[C/'prepare_checker.py',C/'native-datum-audit-template.pyfrag',C/'check_concise.unsealed.py',C/'check_foundation_core.py',C/'template-self-check.json',B/'manifest.json',B/'scripts/check_concise.py',B/'scripts/check_foundation_core.py',B/'verification/concise-audit.json',B/'verification/concise-dependencies-raw.json',Path(__file__)]
o={'status':'passed','unresolved':[],'scope':'Independent bounded AST restoration, complete819 baseline route replay, source-policy review and unsealed guard probes. No new Lean audit or main writes; final canonical contract remains unsealed.','ready_for_main_application':False,'reviewed_checker_sha256':sha(C/'check_concise.unsealed.py'),'reviewed_foundation_checker_sha256':sha(C/'check_foundation_core.py'),'reviewed_files':{str(p.relative_to(R)):sha(p) for p in paths},'old_route_records_replayed':819,'old_route_records_exact':True,'old_full_ast_restored_after_exact_insertions':True,'foundation_delta':'Four exact module additions only; every other AST node preserved.','core_policy':'Separate exact canonical module and public-theorem owners, retaining prior legacy-prefix/native-geometry boundary.','route_policy':['Every new owner is checked against exact kind/axioms plus a complete local TYPE/BODY closure gate, including explicitly measured context suppliers.','Generic fixed-certificate independence requires all four known fixed suppliers in the monitored forbidden set.','Selected diagnostic routes are excluded from ordinary construction routes and must have exactly the declared hits; the numeric-helper diagnostic cannot widen to a mathematical companion law.','All selected ordinary routes enforce required, forbidden, direct body and axiom-exclusion boundaries; imported external requirements remain bound to separately frozen full imported evidence.'],'pending':['Final canonical140 source/owner/census/full-imported contracts','Sealed checker preflight with falsified-evidence tests','Exact final helper/evidence hashes and preserved package']}
(D/'template-independent-review.json').write_text(json.dumps(o,indent=2)+'\n');print('template review',sha(D/'template-independent-review.json'))
