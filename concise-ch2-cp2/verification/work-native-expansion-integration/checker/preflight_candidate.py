"""Actual canonical166 metadata preflight; never launch Lean or write main."""
from pathlib import Path
from collections import Counter
from copy import deepcopy
import json,hashlib,argparse
D=Path(__file__).resolve().parent;T=D.parent;R=T.parents[1];A=R/'verification/native-finite-expansion-canonical-checkpoint';B=D/'baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--sealed',action='store_true');args=p.parse_args()
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['main155_sources_unchanged'] and run['all_actual_imported_modules_bound'];assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for rel,h in read(A/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
basepins=read(B/'manifest.json')
for rel,h in basepins['files'].items():assert sha(B/rel)==h,rel
baseline=read(B/'concise-audit.json');oldrows={r['name']:r for r in read(B/'concise-dependencies-raw.json')};fresh={r['name']:r for r in read(A/'owned-axioms.json')['rows']};owned=read(A/'owned-contract.json');raw=read(A/'local-references-raw.json');rows=[]
assert len(oldrows)==12569 and len(fresh)==len(owned)==193 and set(fresh)==set(owned)
for r in raw:
 n=r['name']
 if n in fresh:
  q=fresh[n];assert q['equal'] and q['builtin_axioms']==q['memoized_axioms'];assert owned[n]=={'module':r['module'],'kind':r['kind'],'axioms':sorted(q['builtin_axioms'])};rows.append({**r,'axioms_audited':True,'axioms':sorted(q['builtin_axioms'])})
 else:
  o=oldrows[n];assert all(o[k]==v for k,v in r.items()),n;rows.append({**r,'axioms_audited':o['axioms_audited'],'axioms':o['axioms']})
assert set(oldrows)<=set(r['name'] for r in raw) and len(raw)==12762
sources=read(T/'canonical-source-cohort.json')['sources'];assert len(sources)==166
specs=read(A/'route-specs.json');gates=read(A/'local-all-owned-route-gates.json');fixed=read(A/'fixed-supplier-inventory.json');historical=sorted(r['name'] for r in read(A/'historical-supplier-inventory.json'));contexts={}
for s in gates.values():
 if s['diagnostic_expected_present']:contexts.setdefault(s['diagnostic_kind'],set()).update(s['diagnostic_expected_present'])
contexts={k:sorted(v) for k,v in contexts.items()}
c=read(A/'census-final.json');assert c['status']=='passed';census={k:c[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};census['source_count']=c['concise_modules']
path=D/('check_concise.py' if args.sealed else 'check_concise.unsealed.py');scope={'__file__':str(path),'__name__':'native_finite_expansion_private_preflight'};exec(compile(path.read_text(),str(path),'exec'),scope)
core=scope['NATIVE_FINITE_EXPANSION_CORE_MODULES'];coreowned={n:v for n,v in owned.items() if v['module'] in core};corepublic=sorted(n for n,v in coreowned.items() if v['kind']=='theorem' and n.startswith('Concise.'))
assert len(coreowned)==63 and len(corepublic)==19
updates={'NATIVE_FINITE_EXPANSION_ROUTE_SPECS':specs,'NATIVE_FINITE_EXPANSION_OWNED':owned,'NATIVE_FINITE_EXPANSION_SHARED_OWNED':{},'NATIVE_FINITE_EXPANSION_OWNED_GATES':gates,'NATIVE_FINITE_EXPANSION_CENSUS':census,'NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS':corepublic,'NATIVE_FINITE_EXPANSION_FIXED_SUPPLIERS':fixed,'NATIVE_FINITE_EXPANSION_HISTORICAL_SUPPLIERS':historical,'NATIVE_FINITE_EXPANSION_CONTEXT_KINDS':contexts,'FINAL_SOURCE_COHORT':sorted(sources)}
updates.update({k:census for k in ['KERNEL_PAIRING_CENSUS','NATIVE_GEOMETRY_CENSUS','NATIVE_DATUM_CENSUS','NATIVE_KERNEL_RETURN_CENSUS']})
if args.sealed:
 for k,v in updates.items():assert scope[k]==v,k
else:scope.update(updates);scope['NATIVE_FINITE_EXPANSION_IMPORTED_EVIDENCE']={'canonical_routes_sha256':sha(A/'routes.json')};scope['NATIVE_FINITE_EXPANSION_SCOPE']='Canonical166 preflight. Z10 plus separately labelled W1 external assembly; no joint numeric Specification claim.'
geometry=scope['geometric_construction_audit'](rows)
newaudit=scope['native_finite_expansion_audit'](rows,geometry,sources)
assert (newaudit['owned_declaration_count'],newaudit['all_owned_route_count'],newaudit['route_count'],newaudit['diagnostic_route_count'],newaudit['shared_owned_gate_count'])==(193,193,27,33,0)
# Preserve old records as complete objects, allowing only independently enumerated
# expansions of unchanged forbidden prefixes to new local vertices.
deltas=[];newnames=set(r['name'] for r in raw)-oldrows.keys()
def compare(expected,actual,path):
 if expected==actual:return
 if isinstance(expected,dict) and isinstance(actual,dict):
  assert expected.keys()==actual.keys(),path
  for k in expected:compare(expected[k],actual[k],path+[k])
 elif path[-1]=='forbidden_absent' and isinstance(expected,list) and isinstance(actual,list):
  assert expected==sorted(set(expected)) and actual==sorted(set(actual))
  added=set(actual)-set(expected);removed=set(expected)-set(actual)
  assert added and added<=newnames and not removed,(path,added,removed)
  deltas.append({'path':path,'old':expected,'new':actual,'added':sorted(added),'removed':[]})
 else:raise AssertionError((path,expected,actual))
for n,v in baseline['geometric_construction_audit']['routes'].items():compare(v,geometry['routes'][n],['geometric_construction_audit','routes',n])
oldoutputs={}
for fn in ['certificate_route_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
 oldoutputs[fn]=scope[fn](rows);compare(baseline[fn],oldoutputs[fn],[fn])
for fn in ['domain_frame_audit','scope_frame_bisector_audit']:
 oldoutputs[fn]=scope[fn](rows,geometry);compare(baseline[fn],oldoutputs[fn],[fn])
fn='calibration_bisector_audit';oldoutputs[fn]=scope[fn](rows,geometry,read(B/'concise-completeness-type-axioms.json'));compare(baseline[fn],oldoutputs[fn],[fn])
fn='incidence_validity_audit';oldoutputs[fn]=scope[fn](rows,geometry,sources);expected=deepcopy(baseline[fn]);expected['source_count']=166;compare(expected,oldoutputs[fn],[fn])
for fn in ['kernel_pairing_audit','native_geometry_audit','native_datum_audit','native_kernel_return_audit']:
 oldoutputs[fn]=scope[fn](rows,geometry,sources);expected=deepcopy(baseline[fn]);expected['compiled_census']=census;compare(expected,oldoutputs[fn],[fn])
assert len(baseline['native_datum_audit']['all_owned_routes'])==327 and len(baseline['native_kernel_return_audit']['all_owned_routes'])==409
expansion={'status':'passed-exact-additive-old-prefix-comparison','baseline_report_sha256':sha(B/'concise-audit.json'),'canonical_graph_sha256':sha(A/'local-references-raw.json'),'old_selected_route_records':1032,'old_native_datum_owner_gates':327,'old_native_kernel_owner_gates':409,'changed_old_report_fields':len(deltas),'deltas':deltas,'automatic_new_exclusions':sorted({x for d in deltas for x in d['added']}),'old_exclusions_removed':[],'old_dependency_count_changes':[],'all_other_old_fields_exact_after_global_census_maintenance':True}
if args.sealed:assert read(D/'old-prefix-expansion-contract.json')==expansion
else:(D/'old-prefix-expansion-contract.json').write_text(json.dumps(expansion,indent=2)+'\n')
def route_count(v):
 if isinstance(v,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=v.keys():return 1
  return sum(route_count(x) for x in v.values())
 if isinstance(v,list):return sum(route_count(x) for x in v)
 return 0
assert route_count(baseline)==1032 and route_count(newaudit['all_owned_routes'])==0
report=deepcopy(baseline);report.update(oldoutputs);report['geometric_construction_audit']=geometry;report['native_finite_expansion_audit']=newaudit
assert route_count(report)==1032+60+27==1119 and len(geometry['routes'])==455
# Compare actual fixed-provider reporting, independently of which are permitted
# or monitored by any particular route's exclusions.
by={r['name']:r for r in rows};cache={}
def closure(root):
 if root not in cache:
  pending=[root];seen=set()
  while pending:
   n=pending.pop()
   if n not in seen:seen.add(n);pending.extend(by[n]['type_references']);pending.extend(by[n]['body_references'])
  cache[root]=seen
 return cache[root]
for root,rec in {**newaudit['routes'],**newaudit['diagnostics'],**newaudit['all_owned_routes']}.items():assert rec['fixed_suppliers_reached']==sorted(set(fixed)&closure(root)),root
negative=[]
def reject(label,mutate_rows=None,mutate_contract=None,changed_sources=None):
 bad=deepcopy(rows);saved={k:deepcopy(scope[k]) for k in ['NATIVE_FINITE_EXPANSION_ROUTE_SPECS','NATIVE_FINITE_EXPANSION_OWNED_GATES']}
 if mutate_rows:mutate_rows({r['name']:r for r in bad})
 if mutate_contract:mutate_contract(scope)
 try:scope['native_finite_expansion_audit'](bad,geometry,sources if changed_sources is None else changed_sources)
 except scope['AuditError'] as e:negative.append({'case':label,'rejected':True,'reason':str(e)})
 else:raise AssertionError('Corruption accepted: '+label)
 finally:scope.update(saved)
generic=next(n for n,v in specs.items() if n.endswith('.accepted_sound'))
oldlaw='Drk.FPL.GeneratedSectionPresentations.transported_expansion';target='Concise.NativeExpansionCore.accepted';assert oldlaw in historical and target in fixed
reject('old expansion theorem in generic TYPE',lambda b:b[generic]['type_references'].append(oldlaw))
reject('fixed proof in generic TYPE',lambda b:b[generic]['type_references'].append(target))
reject('independence contradicts fixed exception',mutate_contract=lambda s:s['NATIVE_FINITE_EXPANSION_OWNED_GATES'][generic]['fixed_suppliers_expected_present'].append(target))
reject('fixed proof relabeled historical',mutate_contract=lambda s:s['NATIVE_FINITE_EXPANSION_OWNED_GATES'][generic]['diagnostic_expected_present'].append(target))
for kind in sorted(contexts):
 n=next(n for n,v in gates.items() if v['diagnostic_kind']==kind)
 reject(kind+' erased',mutate_contract=lambda s,n=n:s['NATIVE_FINITE_EXPANSION_OWNED_GATES'][n].update(diagnostic_expected_present=[],diagnostic_kind='none'))
core_name=corepublic[0]
reject('core propext injected',lambda b:b[core_name].update(axioms=['propext']))
reject('fresh AX evidence erased',lambda b:b[core_name].update(axioms_audited=False))
reject('exact core owner changed',lambda b:b[core_name].update(module='Concise.NativeFiniteSumSemantics'))
reject('old theorem ban removed',mutate_contract=lambda s:s['NATIVE_FINITE_EXPANSION_OWNED_GATES'][generic]['forbidden'].remove(oldlaw))
reject('fixed proof ban removed',mutate_contract=lambda s:s['NATIVE_FINITE_EXPANSION_OWNED_GATES'][generic]['forbidden'].remove(target))
reject('canonical source omitted',changed_sources={n:h for n,h in sources.items() if n!='Concise/NativeFiniteSumCore.lean'})
n=next(n for n,v in specs.items() if v['direct_body']);dep=specs[n]['direct_body'][0];reject('required direct BODY edge removed',lambda b:b[n].update(body_references=[x for x in b[n]['body_references'] if x!=dep]))
foundation=read(B/'foundation-core-audit.json');print('foundation_keys',list(foundation.keys()))
out={'status':'passed-sealed166-checker-preflight' if args.sealed else 'passed-canonical166-data-preflight','sealed':args.sealed,'checker_sha256':sha(path),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),'canonical_graph_sha256':sha(A/'local-references-raw.json'),'fresh_owned_axioms_sha256':sha(A/'owned-axioms.json'),'canonical_run_sha256':sha(A/'Audit-result.json'),'actual_fresh_new_axiom_rows':193,'old_owned_axiom_rows_reused':5926,'fresh_shared_old_axiom_rows':0,'old_route_records_preserved':1032,'old_native_datum_owner_gates_preserved':327,'old_native_kernel_owner_gates_preserved':409,'old_prefix_expansion_contract_sha256':sha(D/'old-prefix-expansion-contract.json'),'expanded_old_forbidden_field_updates':len(deltas),'old_guard_changes':[],'old_dependency_count_changes':[],'geometry_route_count':455,'recursive_route_records':1119,'native_finite_expansion_audit':newaudit,'new_core_public_theorems':19,'expected_main_core_public_theorems':557,'expected_fresh_foundation':{'modules':28,'declarations':1470,'theorems':490},'all_owned_gates_separately_enforced':193,'negative_cases':negative,'main_applied':False,'full_main_axiom_audit_claimed':False,'all_old_axioms_claimed_fresh':False,'count_accounting':'1119 selected report locations=1032 old+60 new distinct selected roots+27 ordinary roots also checked in geometry.193 new owner gates remain a separate count.','scope':'Native finite expansions Z10 plus separately labelled external Specification assembly W1; no joint numeric Specification proof/member or foundational closure claim.'}
if args.sealed:out['contract_sha256']=sha(D/'native-finite-expansion-final-contract.json')
outpath=D/('final-preflight.json' if args.sealed else 'canonical-data-preflight.json');outpath.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k not in {'native_finite_expansion_audit','negative_cases'}},indent=2));print('negative_cases',len(negative),'hash',sha(outpath))
