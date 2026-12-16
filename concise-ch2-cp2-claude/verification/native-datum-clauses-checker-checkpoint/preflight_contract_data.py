"""Fresh-canonical metadata/AX preflight, not a full main query or final seal."""
from pathlib import Path
from copy import deepcopy
import hashlib,json
D=Path(__file__).resolve().parent;N=D.parent;R=N.parents[1];A=N/'canonical-audit';B=R/'verification/native-datum-clauses-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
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
scope={'__file__':str(D/'check_concise.unsealed.py'),'__name__':'native_datum_contract_preflight'}
exec(compile((D/'check_concise.unsealed.py').read_text(),str(D/'check_concise.unsealed.py'),'exec'),scope)
c=read(A/'census.json');census={k:c[k] for k in ['local_graph_rows','namespace_theorems','owned_declarations','owned_theorems']};census['source_count']=c['concise_modules']
sources=read(N/'canonical-source-cohort.json')['sources'];assert len(sources)==140
core={n for n,v in owned.items() if v['module'] in scope['NATIVE_DATUM_CORE_MODULES'] and v['kind']=='theorem' and n.startswith('Concise.')};assert len(core)==43
scope.update({'FINAL_SOURCE_COHORT':sorted(sources),'KERNEL_PAIRING_CENSUS':census,'NATIVE_GEOMETRY_CENSUS':census,
 'NATIVE_DATUM_ROUTE_SPECS':read(A/'route-specs.json'),'NATIVE_DATUM_OWNED':owned,'NATIVE_DATUM_OWNED_GATES':read(A/'local-all-owned-route-gates.json'),
 'NATIVE_DATUM_CENSUS':census,'NATIVE_DATUM_CORE_PUBLIC_THEOREMS':sorted(core),'NATIVE_DATUM_IMPORTED_EVIDENCE':{'path':str((A/'routes.json').relative_to(R)),'sha256':sha(A/'routes.json')},
 'NATIVE_DATUM_SCOPE':'Private metadata preflight; final canonical raw preservation and sealed source bindings remain separate.'})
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
out={'status':'passed-private-canonical-data-preflight','sealed':False,'main_applied':False,'checker_sha256':sha(D/'check_concise.unsealed.py'),'template_sha256':sha(D/'native-datum-audit-template.pyfrag'),
 'canonical_graph_sha256':sha(A/'local-references-raw.json'),'fresh_owned_axioms_sha256':sha(A/'owned-axioms.json'),'actual_fresh_new_axiom_rows':327,'old_owned_axiom_rows_reused':5192,'old_route_records_preserved':819,
 'old_guard_changes':[],'old_dependency_count_changes':[],'geometry_route_count':393,'native_datum_audit':native,'new_core_public_theorems':43,'expected_main_core_public_theorems':baseline['core_theorem_count']+43,
 'expected_recursive_route_records':930,'fresh_old_axiom_queries_claimed':False,'full_main_axiom_audit_claimed':False,'scope':'Actual canonical graph and327 fresh AX rows; every old audit family replayed exactly apart from maintained global census/source_count. Final raw-expression preservation and package sealing remain separate.'}
(D/'canonical-data-preflight.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='native_datum_audit'},indent=2));print('report_sha256',sha(D/'canonical-data-preflight.json'))
