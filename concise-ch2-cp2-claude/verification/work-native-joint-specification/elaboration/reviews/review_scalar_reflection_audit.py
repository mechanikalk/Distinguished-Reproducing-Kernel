from pathlib import Path
from collections import Counter
import json,hashlib
D=Path(__file__).resolve().parent;J=D.parent.parent;A=J/'algebra/audit';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(A/'result.json');i=read(A/'inputs.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'];assert r['inputs_sha256']==sha(A/'inputs.json');assert r['command']==i['command'] and '-DwarningAsError=true' in r['command']
for p,h in i['files'].items():assert sha(Path(p))==h,p
resolved=read(A/'resolved-import-artifacts.json');assert resolved['missing']==[] and len(resolved['rows'])==r['imported_modules']==5336
for x in resolved['rows']:
 assert i['files'][x['artifact']]==x['sha256'];rel=Path(x['module'].replace('.','/')+'.olean');hit=next(Path(b)/rel for b in i['LEAN_PATH'].split(':') if (Path(b)/rel).is_file());assert str(hit)==x['artifact']
raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw)==15176
extras={}
for n,v in g.items():
 assert v['kind']!='missing';all_edges=set(v['dependencies'])|set(v['type_references'])|set(v['body_references']);assert all_edges<=g.keys()
 extra=all_edges-set(v['dependencies'])
 if extra:assert v['kind']=='quotient';extras[n]=sorted(extra)
assert extras=={'Quot.mk':['Quot'],'Quot.lift':['Eq','Quot'],'Quot.ind':['Quot','Quot.mk']}
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert len(owned)==159 and set(read(A/'compiled-inventory.json'))==owned.keys();pol=read(A/'all-owned-route-gates.json');assert pol.keys()==owned.keys();axes={n for n,v in g.items() if v['kind']=='axiom'};cache={}
def closure(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   q=todo.pop()
   if q not in seen:seen.add(q);todo+=list(set(g[q]['dependencies'])|set(g[q]['type_references'])|set(g[q]['body_references']))
  cache[n]=seen
 return cache[n]
for n,v in owned.items():
 c=closure(n);assert v['equal'] and sorted(c&axes)==sorted(v['builtin_axioms'])==sorted(v['memoized_axioms']);p=pol[n];assert p['module']==v['module'] and p['kind']==v['kind'];assert not c&set(p['forbidden']) and not any(q.startswith(pre) for q in c for pre in p['forbidden_prefixes']);assert p['diagnostic_expected_present']==[]
 if p['empty_axioms_required']:assert not v['builtin_axioms'] and not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
routes=read(A/'routes.json');specs=read(A/'route-specs.json');assert len(routes)==len(specs)==31 and routes.keys()==specs.keys()
for n,s in specs.items():
 assert set(s['required'])<=closure(n) and set(s['direct_body'])<=set(g[n]['body_references']);assert routes[n]['required_present']==s['required'] and routes[n]['direct_body_present']==s['direct_body'];assert routes[n]['forbidden_suppliers_reached']==[]
summary=read(A/'summary.json');assert summary['owned_count']==159 and summary['all_owned_routes']==159 and summary['selected_routes']==31 and summary['kernel_tests']==19;assert Counter(v['module'] for v in owned.values())=={'NativeJointScalarReflectionCore':52,'NativeJointScalarReflectionChecks':23,'NativeJointScalarReflectionSemantics':84};assert summary['source_review_sha256']==sha(D/'scalar-reflection-structural-source-review.json')
cr=read(A/'core-import-result.json');ci=read(A/'core-import-inputs.json');assert cr['status']=='passed' and cr['exit_code']==0 and cr['all_inputs_unchanged'] and cr['inputs_sha256']==sha(A/'core-import-inputs.json');assert '-DwarningAsError=true' in cr['command']
for p,h in ci['files'].items():assert sha(Path(p))==h,p
imports=read(A/'core-import-modules.json');assert len(imports)==2061 and not any(n.startswith(('Mathlib','Drk')) for n in imports)
paths=['Audit.lean','run.py','inputs.json','result.json','owned-axioms.json','full-graph.json','compiled-inventory.json','resolved-import-artifacts.json','check_routes.py','all-owned-route-gates.json','route-specs.json','routes.json','summary.json','CoreImports.lean','core-import-inputs.json','core-import-result.json','core-import-modules.json','route-attempt1/check_routes.py']
report={'status':'passed','unresolved':[],'reviewed_sha256':{str(A/p):sha(A/p) for p in paths},'review_helper_sha256':sha(Path(__file__)),'source_review_sha256':sha(D/'scalar-reflection-structural-source-review.json'),'bound_files_rehashed':len(i['files']),'actual_imports_bound':5336,'owned_axiom_sets_replayed':159,'full_graph_nodes':15176,'selected_routes_replayed':31,'all_owner_gates_replayed':159,'core52_and_checks23_all_empty_axioms':True,'core_import_modules_including_Lean_auditor':2061,'core_imports_Mathlib_or_Drk':False,'primitive_quotient_type_edges_separately_preserved':extras,'historical_or_fixed_context_exceptions':[],'schema_correction':'Initial failed helper used nonexistent fixed_suppliers/historical_suppliers keys. Successor uses actual fixed_provider_names/historical_theorem_names keys and removes a schema print; exclusions and required routes otherwise unchanged.','scope':'Independent static collector/memo/input review and Python replay from actual exported full TYPE/BODY/inductive graph. No duplicate Lean sweep. Semantic model requires explicit injective complex interpretation; no joint certificate or foundation elimination claim.'}
p=D/'scalar-reflection-audit-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(sha(p))
