from pathlib import Path
from copy import deepcopy
import hashlib, json
D=Path(__file__).resolve().parent;Q=D.parent;B=Q.parent/'native-geometry-baseline';A=Q/'canonical-audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
contract=read(D/'native-final-contract.json');prep=read(D/'checker-preparation.json')
assert contract['status']=='sealed-canonical-contract' and prep['checker_sha256']==sha(D/'check_concise.py')
for n,h in contract['inputs_sha256'].items():assert sha(Q/n)==h,n
scope={'__file__':str(D/'check_concise.py'),'__name__':'native_final_preflight'}
exec(compile((D/'check_concise.py').read_text(),str(D/'check_concise.py'),'exec'),scope)
oldrows={r['name']:r for r in read(B/'verification/concise-dependencies-raw.json')}
fresh={r['name']:r for r in read(A/'owned-axioms.json')['rows']}
rows=[]
for row in read(A/'local-references-raw.json'):
 n=row['name']
 if n in fresh:
  query=fresh[n];assert query['equal'] and query['builtin_axioms']==query['memoized_axioms']
  assert query['module']==row['module'] and query['kind']==row['kind']
  rows.append({**row,'axioms_audited':True,'axioms':sorted(query['builtin_axioms']),'axiom_evidence':'fresh853 builtin/memo'})
 else:
  prev=oldrows[n];assert all(prev[k]==row[k] for k in row)
  rows.append({**row,'axioms_audited':prev['axioms_audited'],'axioms':prev['axioms'],'axiom_evidence':'frozen119, exact raw-body preservation; not requeried'})
by={r['name']:r for r in rows};baseline=read(B/'verification/concise-audit.json');sources=contract['sources_sha256']
geometry=scope['geometric_construction_audit'](rows)
assert len(geometry['routes'])==346
for root,value in baseline['geometric_construction_audit']['routes'].items():assert geometry['routes'][root]==value
native=scope['native_geometry_audit'](rows,geometry,sources)
assert native['owned_declaration_count']==853 and native['route_count']==51 and native['diagnostic_route_count']==2
kernel=scope['kernel_pairing_audit'](rows,geometry,sources)
assert kernel['routes']==baseline['kernel_pairing_audit']['routes'] and kernel['diagnostics']==baseline['kernel_pairing_audit']['diagnostics']
for fn in ['certificate_route_audit','checker_replacement_audit','membership_implementation_audit','witness_implementation_audit','numeric_soundness_audit','structural_solution_audit']:
 assert scope[fn](rows)==baseline[fn],fn
for fn in ['domain_frame_audit','scope_frame_bisector_audit']:
 assert scope[fn](rows,geometry)==baseline[fn],fn
assert scope['calibration_bisector_audit'](rows,geometry,read(B/'verification/concise-completeness-type-axioms.json'))==baseline['calibration_bisector_audit']
incidence=scope['incidence_validity_audit'](rows,geometry,sources)
oldinc=deepcopy(baseline['incidence_validity_audit']);oldinc['source_count']=130
assert incidence==oldinc
core_public=set(scope['NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS']);assert len(core_public)==195
assert all(fresh[n]['builtin_axioms']==[] for n in core_public)
for n in ['Concise.NativeGeometryCore.nonzeroPremises.eq_3','Concise.NativeGeometryCore.nonzeroPremises.eq_def']:
 assert n not in core_public and fresh[n]['builtin_axioms']==['propext']
negative=[]
def reject(label,call):
 try:call()
 except scope['AuditError'] as e:negative.append({'case':label,'rejected':True,'error':str(e)})
 else:raise AssertionError('Negative accepted: '+label)
def changed(name,**updates):return [{**r,**updates} if r['name']==name else r for r in rows]
root='Concise.NativeGeometryMembership.accepted_sound'
fixed='Concise.NativeQuadranceCore.accepted'
reject('Fixed target acceptance injected into generic TYPE',lambda:scope['native_geometry_audit'](changed(root,type_references=by[root]['type_references']+[fixed]),geometry,sources))
core=next(iter(core_public))
reject('Core propext injected',lambda:scope['native_geometry_audit'](changed(core,axioms=['propext']),geometry,sources))
reject('Core owner unaudited',lambda:scope['native_geometry_audit'](changed(core,axioms_audited=False),geometry,sources))
semantic='Concise.NativeGeometryCore.nonzeroPremises.eq_def'
reject('Semantic propext dishonestly erased',lambda:scope['native_geometry_audit'](changed(semantic,axioms=[]),geometry,sources))
root=next(n for n,s in scope['NATIVE_GEOMETRY_ROUTE_SPECS'].items() if s['direct_body'] and not s['diagnostic_only'])
required=scope['NATIVE_GEOMETRY_ROUTE_SPECS'][root]['direct_body'][0]
reject('Required direct-body supplier removed',lambda:scope['native_geometry_audit'](changed(root,body_references=[n for n in by[root]['body_references'] if n!=required]),geometry,sources))
reject('Source cohort incomplete',lambda:scope['native_geometry_audit'](rows,geometry,list(sources)[1:]))
original=scope['NATIVE_GEOMETRY_ROUTE_SPECS'];replacement=deepcopy(original)
for s in replacement.values():
 if s['diagnostic_only']:s['diagnostic_expected_present']=[]
scope['NATIVE_GEOMETRY_ROUTE_SPECS']=replacement
reject('Known original-history contexts erased',lambda:scope['native_geometry_audit'](rows,geometry,sources))
scope['NATIVE_GEOMETRY_ROUTE_SPECS']=original
for n,h in contract['inputs_sha256'].items():assert sha(Q/n)==h,n
report={'status':'passed-private-final-checker-preflight','main_applied':False,'checker_sha256':sha(D/'check_concise.py'),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),'contract_sha256':sha(D/'native-final-contract.json'),'canonical_graph_sha256':sha(A/'local-references-raw.json'),'canonical_fresh_axioms_sha256':sha(A/'owned-axioms.json'),'actual_fresh_new_axiom_rows':853,'old_owned_AXIOM_rows_reused_with_raw_preservation':4339,'fresh_old_AXIOM_queries_claimed':False,'full_main_axiom_audit_claimed':False,'old_route_records_preserved':715,'old_guard_changes':[],'old_dependency_count_changes':[],'native_geometry_audit':native,'geometric_construction_audit':geometry,'kernel_pairing_audit':kernel,'negative_cases':negative,'native_core_public_theorems':195,'expected_main_core_public_theorems':454,'scope':'Every old audit family replayed unchanged except explicitly maintained source_count/census fields. All853 new owned AX rows are fresh; old4339 AX are frozen119 evidence backed by exact raw-body and reference preservation. Complete main audit and fresh standalone14-module audit remain required after application.'}
(D/'checker-preflight.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['native_geometry_audit','geometric_construction_audit','kernel_pairing_audit','negative_cases']},indent=2));print('negative_cases',len(negative));print('report_sha256',sha(D/'checker-preflight.json'))
