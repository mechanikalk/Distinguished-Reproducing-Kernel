from pathlib import Path
from collections import deque,Counter,defaultdict
import json,hashlib
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];P=R/'verification/work-native-finite-expansions/checkpoint';E=P/'evidence/audit';B=R/'verification/native-kernel-return-canonical-checkpoint'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['all_actual_imported_modules_bound'] and '-DwarningAsError=true' in run['command']
assert run['inputs_sha256']==sha(D/'inputs.json')
for p,h in read(D/'inputs.json')['files'].items():assert sha(Path(p))==h,p
co=read(Y/'canonical-source-cohort.json');mods=co['new_modules'];stems=[m.removeprefix('Concise.') for m in mods]
def rename(s):
 if s in stems:return 'Concise.'+s
 for m in stems:
  if s.startswith('_private.'+m+'.'):return '_private.Concise.'+s[len('_private.'):]
 return s
def mapped(x):
 if isinstance(x,str):return rename(x)
 if isinstance(x,list):return [mapped(v) for v in x]
 if isinstance(x,dict):return {rename(k):mapped(v) for k,v in x.items()}
 return x
G={r['name']:r for r in read(D/'full-graph.json')};raw=read(D/'local-references-raw.json');local={r['name']:r for r in raw};rows=read(D/'owned-axioms.json')['rows'];owners={r['name']:{'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms'])} for r in rows}
shared_rows=read(D/'shared-owned-axioms.json')['rows'];shared={r['name']:{'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms'])} for r in shared_rows}
classified={r['name']:r for r in read(D/'shared-prototype-inventory.json')}
assert set(shared)==set(classified)
assert all(r['equal'] and r['builtin_axioms']==r['memoized_axioms'] and r['module']==classified[r['name']]['module'] for r in shared_rows)
all_contracts=owners|shared
assert len(owners)+len(shared)==193 and all(r['equal'] and r['builtin_axioms']==r['memoized_axioms'] for r in rows)
assert all(set(r['dependencies'])<=G.keys() and r['kind']!='missing' for r in G.values())
oldrows=read(B/'local-references-raw.json');old={r['name']:r for r in oldrows};assert len(old)==12569
keys=['name','module','kind','body_available','type_references','body_references']
for n,r in old.items():assert {k:r[k] for k in keys}==local[n],n
assert set(local)-old.keys()==owners.keys()
specs=mapped(read(E/'route-specs.json'));gates=mapped(read(E/'all-owned-route-gates.json'));assert set(gates)==set(all_contracts)
prototype_specs=json.loads(json.dumps(specs));prototype_gates=json.loads(json.dumps(gates))
for n in shared:gates[n]['module']=shared[n]['module']
previous_suppliers=read(E/'monitored-historical-supplier-inventory.json');historical=read(D/'historical-supplier-inventory.json');old_suppliers={r['name'] for r in previous_suppliers};actual_suppliers={r['name'] for r in historical};supplier_set=old_suppliers|actual_suppliers;assert len(old_suppliers)==323
additional=actual_suppliers-old_suppliers
assert old_suppliers-actual_suppliers=={'Drk.DRK.ClosureProposal.mk.congr_simp'}
# Newly imported monitored modules may expose additional theorem names. Extend bans,
# retain every previously approved diagnostic exactly, and require all additions absent.
for s in [*specs.values(),*gates.values()]:s['forbidden']=sorted(set(s['forbidden'])|additional)
fixed=set(mapped(read(E/'fixed-supplier-inventory.json')));assert len(fixed)==27
core=set('Concise.'+m for m in read(P/'evidence/prototype-source-cohort.json')['core_modules'])
cache={}
def closure(root):
 if root not in cache:
  reached=set();todo=[root]
  while todo:
   n=todo.pop()
   if n in reached:continue
   reached.add(n);todo+=G[n]['dependencies']
  cache[root]=reached
 return cache[root]
def path(root,target):
 q=deque([root]);prev={root:None}
 while q:
  n=q.popleft()
  if n==target:break
  for z in G[n]['dependencies']:
   if z in prev:continue
   k='TYPE' if z in G[n]['type_references'] else 'BODY' if z in G[n]['body_references'] else 'CONSTRUCTOR';prev[z]=(n,k);q.append(z)
 assert target in prev;out=[];n=target
 while prev[n]:
  p,k=prev[n];out.append({'from':p,'edge':k,'to':n});n=p
 return out[::-1]
owner_results=[]
for n,g in gates.items():
 reached=closure(n);expected=set(g['diagnostic_expected_present']);fixed_expected=set(g['fixed_suppliers_expected_present'])
 assert all_contracts[n]=={k:g[k] for k in ['module','kind','axioms']}
 assert reached&supplier_set==expected,(n,'historical',reached&supplier_set,expected)
 assert reached&fixed==fixed_expected,(n,'fixed',reached&fixed,fixed_expected)
 assert reached&set(g['forbidden'])==expected|fixed_expected
 assert not any(any(z.startswith(p) for p in g['forbidden_prefixes']) for z in reached)
 if g['fixed_certificate_independence']:assert fixed<=set(g['forbidden']) and not fixed_expected and not reached&fixed
 if all_contracts[n]['module'] in core:
  assert all_contracts[n]['axioms']==[] and g['core_empty_axioms']
  assert not any(G[z]['module'].startswith(('Drk.','Mathlib.')) for z in reached)
 owner_results.append({'name':n,'passed':True,'full_dependency_count':len(reached),'historical_suppliers_reached':sorted(expected),'fixed_suppliers_reached':sorted(fixed_expected),'diagnostic_kind':g['diagnostic_kind'],'fixed_certificate_independence':g['fixed_certificate_independence']})
route_results=[]
for n,s in specs.items():
 reached=closure(n);required=set(s['required'])|set(s.get('external_required',[]));direct=set(s['direct_body']);expected=set(s['diagnostic_expected_present']);allowedfixed=set(s.get('fixed_suppliers_expected_present',[]))
 assert required<=reached,(n,'required',required-reached)
 assert direct<=set(G[n]['body_references']),(n,'direct',direct-set(G[n]['body_references']))
 assert reached&supplier_set==expected
 assert set(s['forbidden'])&reached==expected|allowedfixed,(n,'forbidden',set(s['forbidden'])&reached,expected|allowedfixed)
 assert not any(any(z.startswith(p) for p in s['forbidden_prefixes']) for z in reached)
 if s['fixed_certificate_independence']:assert not reached&fixed
 route_results.append({'root':n,'group':s['group'],'passed':True,'full_dependency_count':len(reached),'required_present':sorted(required),'direct_body_required_present':sorted(direct),'historical_suppliers_reached':sorted(expected),'fixed_suppliers_reached':sorted(reached&fixed),'diagnostic_kind':s.get('diagnostic_kind','none'),'diagnostic_only':s['diagnostic_only'],'fixed_certificate_independence':s['fixed_certificate_independence'],'historical_paths':{x:path(n,x) for x in sorted(expected)}})
def localize(s):
 out=dict(s)
 for k in ['required','direct_body','forbidden']:
  values=set(s.get(k,[]));out['full_'+k]=sorted(values);out['external_'+k]=sorted(values-local.keys());out[k]=sorted((values&local.keys())|({'sorryAx'}&values))
 out['forbidden_prefixes_without_local_vertices']=[p for p in s.get('forbidden_prefixes',[]) if not any(n.startswith(p) for n in local)]
 out['forbidden_prefixes']=[p for p in s.get('forbidden_prefixes',[]) if any(n.startswith(p) for n in local)]
 assert set(s['diagnostic_expected_present'])<=local.keys()
 return out
local_specs={n:localize(s) for n,s in specs.items()};local_gates={n:localize(g) for n,g in gates.items()}
by=defaultdict(list)
for n,g in local_gates.items():
 if n in owners:by[owners[n]['module']].append(g)
module_exclusions={m:{'forbidden':sorted(set.intersection(*(set(g['forbidden'])-set(g['diagnostic_expected_present'])-set(g['fixed_suppliers_expected_present']) for g in gs))),'forbidden_prefixes':sorted(set.intersection(*(set(g['forbidden_prefixes']) for g in gs)))} for m,gs in by.items()}
newcore={n:r for n,r in owners.items() if r['module'] in core};assert len(newcore)==63
combined=read(B/'combined-owned-axiom-metadata.json');assert len(combined)==5926
for n,r in shared.items():assert {k:combined[n][k] for k in ['module','kind','axioms']}==r
combined.update({n:dict(r,axiom_source='fresh-canonical166 builtin and memo') for n,r in all_contracts.items()})
headers=mapped(read(E/'source-headers.json'))
for h in headers:assert h['name'] in owners and owners[h['name']]['kind']==h['kind']
imports=read(D/'imported-modules.json');histmods={r['module'] for r in historical}
report={'status':'passed','owned_count':len(owners),'shared_owned_gate_count':len(shared),'fresh_new_axiom_queries':len(owners),'fresh_shared_old_axiom_queries':len(shared),'all_owned_exclusion_count':len(owner_results),'diagnostic_owned_count':sum(bool(r['historical_suppliers_reached']) for r in owner_results),'route_count':len(route_results),'ordinary_route_count':sum(not r['diagnostic_only'] for r in route_results),'diagnostic_route_count':sum(r['diagnostic_only'] for r in route_results),'core_owned_count':len(newcore),'core_theorems':sum(r['kind']=='theorem' for r in newcore.values()),'source_header_count':len(headers),'auxiliary_assembly_modules':['Concise.NativeSpecificationAssembly'],'auxiliary_selected_routes':sum(r['root'].startswith('Concise.NativeSpecificationAssembly.') for r in route_results),'configured_historical_modules':12,'actually_imported_historical_modules':len(histmods),'historical_supplier_count':len(supplier_set),'actually_imported_historical_supplier_count':len(actual_suppliers),'monitored_suppliers_absent_from_current_imports':sorted(old_suppliers-actual_suppliers),'prototype_historical_supplier_count':323,'additional_historical_suppliers_forbidden':sorted(additional),'graph_sha256':sha(D/'full-graph.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'all_owned_routes':owner_results,'routes':route_results,'scope':'Exact preserved prototype route directions with fresh canonical ownership and builtin/memo AX. Numeric, scalar, basis and original datum history contexts remain explicit; no claim of eliminating inherited foundations or historical suppliers globally.'}
assert report['route_count']==60 and report['ordinary_route_count']==27 and report['diagnostic_route_count']==33 and report['diagnostic_owned_count']==38
comparison={'status':'passed','old_local_graph_rows_exact':12569,'old_rows_removed':[],'old_rows_changed':[],'new_rows':len(owners),'new_names_exact_actual_owned_inventory':True,'baseline_raw_sha256':sha(B/'local-references-raw.json'),'canonical_raw_sha256':sha(D/'local-references-raw.json'),'raw_compiled_old_proof_comparison_separate':True}
for name,data in [('owned-contract.json',owners),('shared-owned-contract.json',shared),('prototype-route-specs.json',prototype_specs),('prototype-all-owned-route-gates.json',prototype_gates),('new-core-owner-contract.json',newcore),('all-owned-route-gates.json',gates),('full-route-specs.json',specs),('route-specs.json',local_specs),('local-all-owned-route-gates.json',local_gates),('module-exclusions.json',module_exclusions),('fixed-supplier-inventory.json',sorted(fixed)),('prototype-historical-supplier-inventory.json',previous_suppliers),('combined-owned-axiom-metadata.json',combined),('source-headers.json',headers),('global-reference-comparison.json',comparison),('routes.json',report)]:
 (D/name).write_text(json.dumps(data,indent=2)+'\n')
strengthening={'status':'passed','prototype_supplier_count':323,'canonical_supplier_count':len(actual_suppliers),'monitored_supplier_count':len(supplier_set),'previously_monitored_suppliers_not_currently_imported':sorted(old_suppliers-actual_suppliers),'additional_suppliers':sorted(additional),'additional_supplier_rows':[r for r in historical if r['name'] in additional],'old_exclusions_removed':[],'diagnostics_changed':[],'fixed_supplier_policy_changed':False,'all_additional_suppliers_absent_from_all193_queried_closures':all(not closure(n)&additional for n in all_contracts),'new_owned_gate_count':len(owners),'shared_old_gate_count':len(shared),'full_specs_sha256':sha(D/'full-route-specs.json'),'prototype_full_specs_sha256':sha(D/'prototype-route-specs.json')}
assert len(additional)==0 and strengthening['all_additional_suppliers_absent_from_all193_queried_closures']
(D/'historical-visibility-extension.json').write_text(json.dumps(strengthening,indent=2)+'\n')
census=read(D/'census.json');census.update(status='passed',fresh_axiom_queries_completed=193,fresh_new_owned_axiom_queries=len(owners),fresh_shared_old_axiom_queries=len(shared),raw_census_sha256=sha(D/'census.json'),audit_result_sha256=sha(D/'Audit-result.json'))
(D/'census-final.json').write_text(json.dumps(census,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['routes','all_owned_routes']},indent=2))
