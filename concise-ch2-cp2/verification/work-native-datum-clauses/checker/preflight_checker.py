"""Replay the sealed140 checker against final canonical evidence; no main audit or writes."""
from pathlib import Path
from copy import deepcopy
import hashlib,json
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];A=R/'verification/native-datum-clauses-canonical-checkpoint';B=R/'verification/native-datum-clauses-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
contract=read(D/'native-datum-final-contract.json')
assert contract['status']=='sealed-canonical-contract'
for rel,h in contract['inputs_sha256'].items():assert sha(N/rel)==h,rel
prep=read(D/'checker-preparation.json')
assert prep['checker_sha256']==sha(D/'check_concise.py')
assert prep['foundation_checker_sha256']==sha(D/'check_foundation_core.py')==contract['foundation_checker_sha256']
assert contract['template_sha256']==sha(D/'native-datum-audit-template.pyfrag')
run=read(A/'Audit-result.json');assert run['exit_code']==0 and run['bound_source_artifact_files_unchanged'] and run['main130_sources_unchanged']
assert run['inputs_sha256']==sha(A/'inputs.json')
oldrows={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json')};fresh={r['name']:r for r in read(A/'owned-axioms.json')['rows']};raw=read(A/'local-references-raw.json');owned=read(A/'owned-contract.json')
assert len(fresh)==len(owned)==327
rows=[]
for row in raw:
 name=row['name']
 if name in fresh:
  q=fresh[name];assert q['equal'] and q['builtin_axioms']==q['memoized_axioms'] and q['module']==row['module'] and q['kind']==row['kind']
  rows.append({**row,'axioms_audited':True,'axioms':sorted(q['builtin_axioms']),'axiom_evidence':'fresh327 builtin/memo'})
 else:
  old=oldrows[name];assert all(old[k]==v for k,v in row.items()),name
  rows.append({**row,'axioms_audited':old['axioms_audited'],'axioms':old['axioms'],'axiom_evidence':'frozen130; raw old5192 preservation is separate evidence, not fresh AX'})
assert set(oldrows)<=set(r['name'] for r in raw)
scope={'__file__':str(D/'check_concise.py'),'__name__':'native_datum_contract_preflight'}
exec(compile((D/'check_concise.py').read_text(),str(D/'check_concise.py'),'exec'),scope)
census=contract['census'];sources=contract['sources_sha256']
assert scope['FINAL_SOURCE_COHORT']==sorted(sources)
for key,field in [('NATIVE_DATUM_ROUTE_SPECS','route_specs'),('NATIVE_DATUM_OWNED','new_owned_contract'),('NATIVE_DATUM_OWNED_GATES','all_owned_route_gates'),('NATIVE_DATUM_CENSUS','census'),('NATIVE_DATUM_IMPORTED_EVIDENCE','frozen_full_imported_route_evidence'),('NATIVE_DATUM_SCOPE','scope')]:
 assert scope[key]==contract[field],key
core={n for n,v in owned.items() if v['module'] in scope['NATIVE_DATUM_CORE_MODULES'] and v['kind']=='theorem' and n.startswith('Concise.')}
assert len(core)==43 and sorted(core)==scope['NATIVE_DATUM_CORE_PUBLIC_THEOREMS']
baseline=read(B/'verification/concise-audit.json');geometry=scope['geometric_construction_audit'](rows);assert len(geometry['routes'])==393
for root,value in baseline['geometric_construction_audit']['routes'].items():assert geometry['routes'][root]==value,root
native=scope['native_datum_audit'](rows,geometry,sources)
assert native['owned_declaration_count']==native['all_owned_route_count']==327 and native['route_count']==47 and native['diagnostic_route_count']==17
for fn in ['certificate_route_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
 assert scope[fn](rows)==baseline[fn],fn
for fn in ['domain_frame_audit','scope_frame_bisector_audit']:assert scope[fn](rows,geometry)==baseline[fn],fn
assert scope['calibration_bisector_audit'](rows,geometry,read(B/'verification/concise-completeness-type-axioms.json'))==baseline['calibration_bisector_audit']
old_inc=deepcopy(baseline['incidence_validity_audit']);old_inc['source_count']=140
assert scope['incidence_validity_audit'](rows,geometry,sources)==old_inc
for fn in ['kernel_pairing_audit','native_geometry_audit']:
 old=deepcopy(baseline[fn]);old['compiled_census']=census
 assert scope[fn](rows,geometry,sources)==old,fn
# Count the same structural route records used by the immutable baseline inventory.
def route_count(value):
 if isinstance(value,dict):
  if {'required_present','forbidden_absent','local_dependency_count'} <= value.keys():return 1
  return sum(route_count(v) for v in value.values())
 if isinstance(value,list):return sum(route_count(v) for v in value)
 return 0
assert route_count(baseline)==819
report=deepcopy(baseline);report['geometric_construction_audit']=geometry;report['native_datum_audit']=native
assert route_count(report)==930 and route_count(native['all_owned_routes'])==0
# Corrupt only isolated data/contracts, restore every temporary binding after each probe.
negative=[]
def reject(label, mutate_rows=None, mutate_contract=None, changed_sources=None):
 bad=deepcopy(rows);saved={k:deepcopy(scope[k]) for k in ['NATIVE_DATUM_ROUTE_SPECS','NATIVE_DATUM_OWNED_GATES']}
 if mutate_rows:mutate_rows({r['name']:r for r in bad})
 if mutate_contract:mutate_contract(scope)
 try:
  scope['native_datum_audit'](bad,geometry,sources if changed_sources is None else changed_sources)
 except scope['AuditError'] as e:negative.append({'case':label,'rejected':True,'reason':str(e)})
 else:raise AssertionError('Corruption accepted: '+label)
 finally:scope.update(saved)
generic='Concise.NativeUniquePairMembership.accepted_sound'
oldlaw='Drk.FPL.CarriedAnchorFrame.companion_unique'
fixed='Concise.NativeCompanionCore.accepted'
reject('old geometric law injected into generic TYPE',lambda b:b[generic]['type_references'].append(oldlaw))
reject('fixed target proof injected into generic TYPE',lambda b:b[generic]['type_references'].append(fixed))
core_name=sorted(core)[0]
reject('core propext injected',lambda b:b[core_name].update(axioms=['propext']))
reject('core query evidence removed',lambda b:b[core_name].update(axioms_audited=False))
eqdef='Concise.NativeUniquePairCore.checkExistence.eq_def'
assert owned[eqdef]['module']=='Concise.NativeUniquePairSemantics' and owned[eqdef]['axioms']==['propext']
reject('semantic-owned generated axiom erased',lambda b:b[eqdef].update(axioms=[]))
root=next(n for n,v in contract['route_specs'].items() if v['direct_body'] and not v['diagnostic_only'])
direct=contract['route_specs'][root]['direct_body'][0]
reject('required direct proof reference removed',lambda b:b[root].update(body_references=[n for n in b[root]['body_references'] if n!=direct]))
reject('canonical source omitted',changed_sources={n:v for n,v in sources.items() if n!='Concise/NativeIdealCore.lean'})
numeric=next(n for n,v in contract['route_specs'].items() if v.get('diagnostic_kind')=='inherited-numeric-index-helper')
reject('numeric diagnostic widened to a geometric law',mutate_contract=lambda s:s['NATIVE_DATUM_ROUTE_SPECS'][numeric]['diagnostic_expected_present'].append(oldlaw))
datum=next(n for n,v in contract['route_specs'].items() if v.get('diagnostic_kind')=='inherited-datum-existence-history')
reject('known original datum context erased',mutate_contract=lambda s:s['NATIVE_DATUM_ROUTE_SPECS'][datum].update(diagnostic_expected_present=[],diagnostic_only=False))
reject('independence flag contradicts fixed-proof diagnostic',mutate_contract=lambda s:s['NATIVE_DATUM_OWNED_GATES'][generic]['diagnostic_expected_present'].append(fixed))
reject('imported-only prefix has local vertices',mutate_contract=lambda s:s['NATIVE_DATUM_OWNED_GATES'][generic]['forbidden_prefixes_without_local_vertices'].append('Concise.NativeIdealCore'))
reject('exact module owner changed',lambda b:b[core_name].update(module='Concise.NativeIdealSemantics'))
assert len(negative)==12 and scope['NATIVE_DATUM_ROUTE_SPECS']==contract['route_specs'] and scope['NATIVE_DATUM_OWNED_GATES']==contract['all_owned_route_gates']
out={'status':'passed-private-sealed140-checker-preflight','sealed':True,'main_applied':False,
 'checker_sha256':sha(D/'check_concise.py'),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),'contract_sha256':sha(D/'native-datum-final-contract.json'),
 'canonical_graph_sha256':sha(A/'local-references-raw.json'),'fresh_owned_axioms_sha256':sha(A/'owned-axioms.json'),
 'actual_fresh_new_axiom_rows':327,'old_owned_axiom_rows_reused':5192,'old_route_records_preserved':819,
 'old_guard_changes':[],'old_dependency_count_changes':[],'geometry_route_count':393,'native_datum_audit':native,
 'new_core_public_theorems':43,'expected_main_core_public_theorems':baseline['core_theorem_count']+43,
 'recursive_route_records':route_count(report),'all_owned_gates_separately_enforced':327,'negative_cases':negative,
 'fresh_old_axiom_queries_claimed':False,'full_main_axiom_audit_claimed':False,
 'expected_fresh_foundation':contract['expected_fresh_foundation'],
 'scope':'Actual final canonical graph and327 fresh AX rows; every old audit family replayed exactly apart from maintained global census/source_count. Old5192 AX reused with exact raw proof preservation, not claimed fresh. Main and standalone foundation audits remain separate.'}
(D/'final-preflight.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in {'native_datum_audit','negative_cases'}},indent=2))
print('negative_cases',len(negative),'report_sha256',sha(D/'final-preflight.json'))
