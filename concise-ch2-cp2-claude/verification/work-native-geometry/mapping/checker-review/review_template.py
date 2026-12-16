"""Independent bounded AST comparison and frozen119 route replay; no main writes."""
from pathlib import Path
import ast,copy,hashlib,importlib.util,json
D=Path(__file__).resolve().parent;K=D.parent.parent/'checker';R=D.parents[3];B=R/'verification/native-geometry-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
files=['prepare_checker.py','native-audit-template.pyfrag','check_concise.unsealed.py','check_foundation_core.py','template-self-check.json','template-preparation.json']
pins={p:sha(K/p) for p in files}
old=ast.parse((K/'baseline/check_concise.py').read_text());new=ast.parse((K/'check_concise.unsealed.py').read_text())
assert sha(K/'baseline/check_concise.py')=='b64582014739d446ad155a07a6196af3213ee0a7c0ae9dfbe65e3d664d351d18'
functions=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)}
origf=functions(old);newf=functions(new);templf=functions(ast.parse((K/'native-audit-template.pyfrag').read_text()))
assert set(newf)-set(origf)==set(templf)=={'native_geometry_specs','native_geometry_audit'}
for name in templf:assert ast.dump(newf[name])==ast.dump(templf[name]),name
class Restore(ast.NodeTransformer):
 def __init__(self):self.removals={}
 def hit(self,k):self.removals[k]=self.removals.get(k,0)+1
 def visit_If(self,node):
  if ast.unparse(node.test)=='NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS is None':self.hit('unsealed-guard');return None
  return self.generic_visit(node)
 def visit_BoolOp(self,node):
  text=ast.unparse(node)
  if text=='name.startswith(CORE_PREFIXES) or name in NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS':self.hit('public-owner-extension');return node.values[0]
  if text=="row['module'] + '.' in CORE_PREFIXES or row['module'] in NATIVE_GEOMETRY_CORE_MODULES":self.hit('all-owner-extension');return node.values[0]
  return self.generic_visit(node)
 def visit_Assign(self,node):
  target=ast.unparse(node.targets[0])
  if target in ["result['native_core_public_ownership']","result['native_geometry_audit']"]:self.hit(target);return None
  return self.generic_visit(node)
r=Restore();restored=r.visit(copy.deepcopy(newf['audit']))
assert ast.dump(restored)==ast.dump(origf['audit'])
assert r.removals=={'unsealed-guard':1,'public-owner-extension':2,"result['native_core_public_ownership']":1,'all-owner-extension':1,"result['native_geometry_audit']":1}
geometry=copy.deepcopy(newf['geometric_construction_audit']);native=[]
for node in list(geometry.body):
 if isinstance(node,ast.For) and ast.unparse(node.iter)=='native_geometry_specs(by_name).items()':native.append(node);geometry.body.remove(node)
assert len(native)==1 and ast.dump(geometry)==ast.dump(origf['geometric_construction_audit'])
assert isinstance(native[0].body[0],ast.If) and ast.unparse(native[0].body[0].test)=="config.get('diagnostic_only', False)" and isinstance(native[0].body[0].body[0],ast.Continue)
for name in origf:
 if name not in {'audit','geometric_construction_audit'}:assert ast.dump(origf[name])==ast.dump(newf[name]),name
restore_module=copy.deepcopy(new);restore_module.body=[n for n in restore_module.body if not (isinstance(n,ast.FunctionDef) and n.name in templf) and not (isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id.startswith('NATIVE_GEOMETRY_'))]
for i,n in enumerate(restore_module.body):
 if isinstance(n,ast.FunctionDef) and n.name=='audit':restore_module.body[i]=restored
 if isinstance(n,ast.FunctionDef) and n.name=='geometric_construction_audit':restore_module.body[i]=geometry
assert ast.dump(restore_module)==ast.dump(old),'Unbounded old module AST change'
f0=ast.parse((K/'baseline/check_foundation_core.py').read_text());f1=ast.parse((K/'check_foundation_core.py').read_text())
modules=lambda t:next(n for n in t.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='MODULES')
m0,m1=modules(f0),modules(f1);assert ast.literal_eval(m1.value)==ast.literal_eval(m0.value)+['Concise.NativeGeometryCore','Concise.NativeQuadranceCore','Concise.NativeGeometryCodecs']
m1.value=copy.deepcopy(m0.value);assert ast.dump(f0)==ast.dump(f1),'Standalone checker changed beyond MODULES'
# Re-evaluate actual old audit functions against frozen119 evidence. The only
# in-memory substitution removes the unsealed new family for this old-family test.
p=K/'check_concise.unsealed.py';spec=importlib.util.spec_from_file_location('native_template_peer',p);checker=importlib.util.module_from_spec(spec);exec(compile(p.read_text(),str(p),'exec'),checker.__dict__)
checker.native_geometry_specs=lambda by_name:{}
report=read(B/'verification/concise-audit.json');rows=read(B/'verification/concise-dependencies-raw.json')
results={}
for key in ['certificate_route_audit','geometric_construction_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
 results[key]=getattr(checker,key)(rows);assert results[key]==report[key],key
construction=results['geometric_construction_audit']
for key in ['domain_frame_audit','scope_frame_bisector_audit']:
 results[key]=getattr(checker,key)(rows,construction);assert results[key]==report[key],key
key='calibration_bisector_audit';results[key]=checker.calibration_bisector_audit(rows,construction,read(B/'verification/concise-completeness-type-axioms.json'));assert results[key]==report[key]
for key in ['incidence_validity_audit','kernel_pairing_audit']:
 results[key]=getattr(checker,key)(rows,construction,report['source_sha256']);assert results[key]==report[key],key
def routes(v):
 if isinstance(v,dict):
  if 'local_dependency_count' in v and 'required_present' in v:yield v
  for w in v.values():yield from routes(w)
 elif isinstance(v,list):
  for w in v:yield from routes(w)
count=sum(1 for v in results.values() for _ in routes(v));assert count==715
assert all(sha(K/p)==h for p,h in pins.items())
result={'status':'passed-independent-unsealed-template-review','unresolved':[], 'reviewed_files_sha256':pins,'old_route_records_replayed':count,'old_functions_restored_exactly':True,'old_module_ast_restored_exactly':True,'standalone_delta':'MODULES append of exactly3 modules; all remaining AST identical.','core_classification':'Legacy CORE_PREFIXES unchanged. New public theorem checks use exact module-owned canonical names; all native core owners checked separately. Semantic-owned namespace helpers are not mislabeled axiom-free.','diagnostic_policy':'Native diagnostic_only rows are excluded from geometric absence gates; native audit requires exact declared reached supplier sets. Final diagnostic inventory remains bound to canonical evidence.','scope':'Independent static source/AST review plus executable replay of all715 old route records against frozen119. No final130 contract, canonical route proof, fresh main audit or application is claimed.','ready_for_main_application':False,'reviewed_checker_sha256':pins['check_concise.unsealed.py'],'reviewed_foundation_checker_sha256':pins['check_foundation_core.py'],'main_files_written':False}
(D/'template-independent-review.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k!='reviewed_files_sha256'},indent=2))
