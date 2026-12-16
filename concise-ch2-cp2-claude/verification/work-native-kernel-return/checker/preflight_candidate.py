"""Replay all current140 audits plus the bounded155 extension on actual canonical data."""
from pathlib import Path
from collections import Counter
from copy import deepcopy
import argparse,json,hashlib
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];B=R/'verification/native-kernel-return-baseline';P=Y/'checkpoint'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
p=argparse.ArgumentParser();p.add_argument('--canonical-dir',type=Path,default=Y/'canonical-audit-v3');p.add_argument('--sealed',action='store_true');args=p.parse_args();A=args.canonical_dir
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and run['main140_sources_unchanged']
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
for rel,h in read(A/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
baseline=read(B/'verification/concise-audit.json');oldrows={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json')}
shared_owned=read(A/'shared-owned-contract.json');shared_fresh={r['name']:r for r in read(A/'shared-owned-axioms.json')['rows']}
assert len(shared_owned)==len(shared_fresh)==2 and set(shared_owned)==set(shared_fresh)
fresh={r['name']:r for r in read(A/'owned-axioms.json')['rows']};raw=read(A/'local-references-raw.json');owned=read(A/'owned-contract.json')
assert len(fresh)==len(owned) and set(fresh)==set(owned) and len(oldrows)==12162
rows=[]
for row in raw:
 n=row['name']
 if n in fresh:
  q=fresh[n];assert q['equal'] and q['builtin_axioms']==q['memoized_axioms'] and q['module']==row['module'] and q['kind']==row['kind']
  assert owned[n]=={'module':q['module'],'kind':q['kind'],'axioms':sorted(q['builtin_axioms'])}
  rows.append({**row,'axioms_audited':True,'axioms':sorted(q['builtin_axioms'])})
 else:
  old=oldrows[n];assert all(old[k]==v for k,v in row.items()),n
  if n in shared_fresh:
   q=shared_fresh[n];assert q['equal'] and q['builtin_axioms']==q['memoized_axioms'] and sorted(q['builtin_axioms'])==sorted(old['axioms'])
   assert shared_owned[n]=={'module':row['module'],'kind':row['kind'],'axioms':sorted(old['axioms'])}
  rows.append({**row,'axioms_audited':old['axioms_audited'],'axioms':old['axioms']})
assert set(oldrows)<=set(r['name'] for r in raw) and len(raw)==len(oldrows)+len(fresh)
cohort=read(Y/'canonical-source-cohort.json');sources=cohort['sources'];assert len(sources)==155
specs=read(A/'route-specs.json');gates=read(A/'local-all-owned-route-gates.json')
fixed=read(P/'evidence/mapping-policy/membership-route-contract.json')['fixed_suppliers']
historical=[r['name'] for r in read(A/'historical-supplier-inventory.json')]
contexts={}
for s in gates.values():
 if s['diagnostic_expected_present']:contexts.setdefault(s['diagnostic_kind'],set()).update(s['diagnostic_expected_present'])
contexts={k:sorted(v) for k,v in contexts.items()}
c=read(A/'census.json');census={k:c[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};census['source_count']=c['concise_modules']
assert census['source_count']==155 and census['owned_declarations']==5519+len(owned)
path=D/('check_concise.py' if args.sealed else 'check_concise.unsealed.py');scope={'__file__':str(path),'__name__':'kernel_return_private_preflight'}
exec(compile(path.read_text(),str(path),'exec'),scope)
core={n for n,s in owned.items() if s['module'] in scope['NATIVE_KERNEL_RETURN_CORE_MODULES'] and s['kind']=='theorem' and n.startswith('Concise.')}
updates={'NATIVE_KERNEL_RETURN_ROUTE_SPECS':specs,'NATIVE_KERNEL_RETURN_SHARED_OWNED':shared_owned,'NATIVE_KERNEL_RETURN_OWNED':owned,'NATIVE_KERNEL_RETURN_OWNED_GATES':gates,'NATIVE_KERNEL_RETURN_CENSUS':census,
 'NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS':sorted(core),'NATIVE_KERNEL_RETURN_FIXED_SUPPLIERS':sorted(fixed),'NATIVE_KERNEL_RETURN_HISTORICAL_SUPPLIERS':sorted(historical),'NATIVE_KERNEL_RETURN_CONTEXT_KINDS':contexts,
 'FINAL_SOURCE_COHORT':sorted(sources),'KERNEL_PAIRING_CENSUS':census,'NATIVE_GEOMETRY_CENSUS':census,'NATIVE_DATUM_CENSUS':census}
if args.sealed:
 for k,v in updates.items():assert scope[k]==v,k
 contract=read(D/'native-kernel-return-final-contract.json')
 for rel,h in contract['inputs_sha256'].items():assert sha(Y/rel)==h,rel
else:
 scope.update(updates);scope['NATIVE_KERNEL_RETURN_IMPORTED_EVIDENCE']={'provisional_canonical_routes_sha256':sha(A/'routes.json')};scope['NATIVE_KERNEL_RETURN_SCOPE']='Actual canonical data preflight, awaiting seal.'
expansion=read(D/'old-prefix-expansion-contract.json')
assert sha(D/'old-prefix-expansion-contract.json')=='a68568143585d4ca6ceac1565d61faf6cf6664ea54f09a80242cfe83d90a9bdf'
assert expansion['baseline_report_sha256']==sha(B/'verification/concise-audit.json') and expansion['canonical_graph_sha256']==sha(A/'local-references-raw.json')
assert expansion['changed_old_report_fields']==len(expansion['deltas'])==257 and not expansion['old_dependency_count_changes'] and not expansion['old_exclusions_removed']
expected_baseline=deepcopy(baseline)
for delta in expansion['deltas']:
 cursor=expected_baseline
 for key in delta['path'][:-1]:cursor=cursor[key]
 assert delta['path'][-1]=='forbidden_absent' and cursor['forbidden_absent']==delta['old'] and not delta['removed']
 assert delta['new']==sorted(set(delta['old'])|set(delta['added'])) and delta['added']==expansion['automatic_new_exclusions']
 cursor['forbidden_absent']=delta['new']
geometry=scope['geometric_construction_audit'](rows)
for n,v in expected_baseline['geometric_construction_audit']['routes'].items():assert geometry['routes'][n]==v,n
newaudit=scope['native_kernel_return_audit'](rows,geometry,sources)
assert (newaudit['owned_declaration_count'],newaudit['all_owned_route_count'])==(len(owned),len(owned)+len(shared_owned))
assert newaudit['shared_owned_gate_count']==2
assert newaudit['route_count']==sum(not s['diagnostic_only'] for s in specs.values()) and newaudit['diagnostic_route_count']==sum(s['diagnostic_only'] for s in specs.values())
for fn in ['certificate_route_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
 assert scope[fn](rows)==expected_baseline[fn],fn
for fn in ['domain_frame_audit','scope_frame_bisector_audit']:assert scope[fn](rows,geometry)==expected_baseline[fn],fn
assert scope['calibration_bisector_audit'](rows,geometry,read(B/'verification/concise-completeness-type-axioms.json'))==expected_baseline['calibration_bisector_audit']
old=deepcopy(expected_baseline['incidence_validity_audit']);old['source_count']=155
assert scope['incidence_validity_audit'](rows,geometry,sources)==old
for fn in ['kernel_pairing_audit','native_geometry_audit','native_datum_audit']:
 old=deepcopy(expected_baseline[fn]);old['compiled_census']=census
 assert scope[fn](rows,geometry,sources)==old,fn
assert len(baseline['native_datum_audit']['all_owned_routes'])==327

def route_count(v):
 if isinstance(v,dict):
  if {'required_present','forbidden_absent','local_dependency_count'}<=v.keys():return 1
  return sum(route_count(x) for x in v.values())
 if isinstance(v,list):return sum(route_count(x) for x in v)
 return 0
assert route_count(baseline)==930 and route_count(newaudit['all_owned_routes'])==0
report=deepcopy(baseline);report['geometric_construction_audit']=geometry;report['native_kernel_return_audit']=newaudit
assert route_count(report)==930+len(specs)+newaudit['route_count']
negative=[]
def reject(label,mutate_rows=None,mutate_contract=None,changed_sources=None):
 bad=deepcopy(rows);saved={k:deepcopy(scope[k]) for k in ['NATIVE_KERNEL_RETURN_ROUTE_SPECS','NATIVE_KERNEL_RETURN_OWNED_GATES']}
 if mutate_rows:mutate_rows({r['name']:r for r in bad})
 if mutate_contract:mutate_contract(scope)
 try:scope['native_kernel_return_audit'](bad,geometry,sources if changed_sources is None else changed_sources)
 except scope['AuditError'] as e:negative.append({'case':label,'rejected':True,'reason':str(e)})
 else:raise AssertionError('Corruption accepted: '+label)
 finally:scope.update(saved)
generic='Concise.NativeEqualityProblemMembership.accepted_sound';oldlaw='Drk.FPL.CarriedAnchorFrame.companion_unique';target='Concise.NativeKernelReturnCore.kernel_accepted';source='Concise.NativeFrameKernelMembership.solution_member_of_source'
reject('old geometric law in generic TYPE',lambda b:b[generic]['type_references'].append(oldlaw))
reject('fixed proof in generic TYPE',lambda b:b[generic]['type_references'].append(target))
reject('retained cross-target fixed proof in frame existence',lambda b:b[source]['type_references'].append(target))
reject('independence contradicts fixed exception',mutate_contract=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][generic]['fixed_suppliers_expected_present'].append(target))
reject('fixed proof relabeled historical',mutate_contract=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][source]['diagnostic_expected_present'].append(target))
for kind in ['inherited-scalar-section-support','inherited-reproductive-basis-context']:
 n=next(n for n,v in gates.items() if v['diagnostic_kind']==kind)
 reject(kind+' erased',mutate_contract=lambda s,n=n:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][n].update(diagnostic_expected_present=[],diagnostic_kind='none'))
core_name=sorted(core)[0]
reject('core propext injected',lambda b:b[core_name].update(axioms=['propext']))
reject('fresh AX evidence erased',lambda b:b[core_name].update(axioms_audited=False))
reject('exact core owner changed',lambda b:b[core_name].update(module='Concise.NativeEqualitySemantics'))
reject('old theorem ban removed',mutate_contract=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][generic]['forbidden'].remove(oldlaw))
reject('independent fixed-proof ban removed',mutate_contract=lambda s:s['NATIVE_KERNEL_RETURN_OWNED_GATES'][generic]['forbidden'].remove(target))
reject('canonical source omitted',changed_sources={n:h for n,h in sources.items() if n!='Concise/NativeEqualityCore.lean'})
n=next(n for n,v in specs.items() if v['direct_body']);dep=specs[n]['direct_body'][0]
reject('required direct BODY edge removed',lambda b:b[n].update(body_references=[x for x in b[n]['body_references'] if x!=dep]))
shared_name=sorted(shared_owned)[0]
reject('shared old owner reassigned to new semantic module',lambda b:b[shared_name].update(module='Concise.NativeEqualitySemantics'))
assert len(negative)==15
base=read(B/'manifest.json');newcore={n:v for n,v in owned.items() if v['module'] in scope['NATIVE_KERNEL_RETURN_CORE_MODULES']}
out={'status':'passed-sealed155-checker-preflight' if args.sealed else 'passed-canonical-data-preflight','sealed':args.sealed,'main_applied':False,
 'checker_sha256':sha(path),'template_sha256':sha(D/'native-kernel-return-audit-template.pyfrag'),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),
 'canonical_graph_sha256':sha(A/'local-references-raw.json'),'fresh_owned_axioms_sha256':sha(A/'owned-axioms.json'),'canonical_run_sha256':sha(A/'Audit-result.json'),
 'actual_fresh_new_axiom_rows':len(fresh),'old_owned_axiom_rows_reused':5517,'fresh_shared_old_axiom_rows':2,'old_route_records_preserved':930,'old_native_datum_owner_gates_preserved':327,
 'old_prefix_expansion_contract_sha256':sha(D/'old-prefix-expansion-contract.json'),'expanded_old_forbidden_field_updates':257,'old_frozen_route_records':930,'old_guard_changes':[],'old_dependency_count_changes':[],'geometry_route_count':len(geometry['routes']),'native_kernel_return_audit':newaudit,
 'new_core_public_theorems':len(core),'expected_main_core_public_theorems':base['core_theorems']+len(core),'recursive_route_records':route_count(report),
 'all_owned_gates_separately_enforced':len(owned)+len(shared_owned),'shared_old_owned_gates':2,'negative_cases':negative,'fresh_old_axiom_queries':2,'all_old_axioms_claimed_fresh':False,'full_main_axiom_audit_claimed':False,
 'expected_fresh_foundation':{'modules':24,'declarations':base['foundation_declarations']+len(newcore),'theorems':base['foundation_theorems']+sum(v['kind']=='theorem' for v in newcore.values())},
 'scope':'Actual canonical local TYPE/BODY graph with fresh new-owner AX; All930 frozen old selected records and327 old owner gates remain preserved; current output adds exactly257 absent-name fields from unchanged prefix predicates plus global census/source_count maintenance. Only two shared old generated declarations receive new focused AX queries; the other5517 AX sets are frozen baseline metadata. No complete main/foundation run claimed.'}
if args.sealed:out['contract_sha256']=sha(D/'native-kernel-return-final-contract.json')
outpath=D/('final-preflight.json' if args.sealed else 'canonical-data-preflight.json');outpath.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['native_kernel_return_audit','negative_cases']},indent=2));print('negative',len(negative),'sha256',sha(outpath))
