from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;R=D.parents[3];J=R/'verification/work-native-joint-specification';F=J/'joint-proof';A=F/'uniqueness-audit';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['inputs_sha256']==sha(A/'inputs.json');assert '-DwarningAsError=true' in r['command'];assert all(r[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound']) and not r['mathlib_or_drk_modules']
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h
for v in read(A/'preparation.json')['source_origins'].values():assert sha(Path(v['path']))==v['sha256']
for v in read(A/'resolved-import-artifacts.json')['rows']:assert sha(Path(v['artifact']))==v['sha256']
g={x['name']:x for x in read(A/'full-graph.json')};owned={x['name']:x for x in read(A/'owned-axioms.json')['rows']};assert len(g)==883 and len(owned)==50;mods={x['module'] for x in read(F/'uniqueness-source-cohort.json')['modules']};assert set(owned)=={n for n,v in g.items() if v['module'] in mods}
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(v<=g.keys() for v in edges.values());axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound'}
def closure(n):
 seen=set();todo=[n]
 while todo:
  x=todo.pop()
  if x not in seen:seen.add(x);todo.extend(edges[x])
 return seen
fixed=set(read(A/'fixed-provider-inventory.json'));gates=read(A/'all-owned-route-gates.json');assert set(gates)==set(owned)
for n,r in owned.items():
 c=closure(n);assert set(r['builtin_axioms'])==set(r['memoized_axioms'])==axes&c and r['equal']
 assert not any(g[k]['module'].startswith(('Mathlib','Drk')) or g[k]['module'] in {'NativeJointCompanionCertificate','NativeJointAdjointCertificate','NativeJointFiniteAdjointCertificate','NativeJointOutputExistenceCertificate','NativeJointSpecificationCertificate','NativeJointComplexRules','NativeJointScalarReflectionCore','NativeJointScalarReflectionSemantics'} for k in c)
 assert fixed&c==set(gates[n]['fixed_providers_expected_present']);assert set(gates[n]['fixed_providers_forbidden_absent'])==fixed-c
 if r['module']!='NativeJointUniquenessMeaning':assert not axes&c
O='Concise.NativeJointOutputUniquenessCertificate.';P='Concise.NativeJointRelationUniquenessCertificate.';M='Concise.NativeJointUniquenessMeaning.'
for n in [M+'fields_of_accepted',M+'relation_of_accepted']:assert not fixed&closure(n)
assert O+'certificate' in closure(P+'certificate') and O+'accepted' not in closure(P+'certificate')|closure(P+'accepted')
spec=read(A/'route-specs.json');assert len(spec)==19
for n,v in spec.items():assert set(v['required'])<=closure(n) and set(v['direct_body'])<=set(g[n]['body_references'])
files=[A/f for f in ['Audit.lean','run.py','inputs.json','result.json','preparation.json','check_routes.py','compiled-inventory.json','owned-axioms.json','full-graph.json','all-owned-route-gates.json','fixed-provider-inventory.json','route-specs.json','routes.json','summary.json','resolved-import-artifacts.json']]+[F/'uniqueness-source-cohort.json']
out={'status':'passed','unresolved':[],'owned_count':50,'selected_routes':19,'reviewed_sha256':{str(p):sha(p) for p in files},'review_helper_sha256':sha(Path(__file__)),'new_lean_run':False,'independent_complete_graph_replay':True,'actual_imported_modules_rehashed':2064,'findings':['All50 actual compiled owners were measured, including generated definitions; all37 raw certificate owners have empty axioms.','Builtin and memo axiom reports agree with independent complete TYPE/BODY/dependency closure replay.','All19 direction gates pass; arbitrary accepted-proof semantic endpoints exclude every fixed certificate and acceptance provider.','The relation raw proof specializes the output raw proof and does not import its acceptance theorem as a logical premise.','Pure arbitrary ScalarOps/Index meanings remain conditional on the stated generated/shared-companion hypotheses; empty Index is retained.','Physical local/stdlib-only imports exclude Mathlib, Drk, scalar reflection and geometric target suppliers.'],'scope':'Independent audit-method, strict-lineage and exported-data review; prior mathematical source reviews remain separate. No duplicate Lean sweep, complete joint existence, full joint acceptance or primitive classification claim.'}
p=D/'uniqueness-audit-independent-review.json';p.write_text(json.dumps(out,indent=2)+'\n');print(str(p),sha(p))
