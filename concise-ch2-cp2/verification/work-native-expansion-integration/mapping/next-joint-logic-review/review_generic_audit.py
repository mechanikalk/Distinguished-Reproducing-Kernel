from pathlib import Path
from collections import Counter
import json,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');J=R/'verification/work-native-joint-specification';D=J/'generic-audit-v2';O=R/'verification/work-native-expansion-integration/mapping/next-joint-logic-review';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(D/'result.json');i=read(D/'inputs.json');prep=read(D/'preparation.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_files_unchanged'] and r['original_sources_artifacts_unchanged'] and r['all_imported_primary_artifacts_bound'];assert r['inputs_sha256']==sha(D/'inputs.json') and r['command']==i['command'] and '-DwarningAsError=true' in r['command'];assert r['mathlib_or_drk_modules']==[]
for p,h in i['files'].items():assert sha(Path(p))==h,p
for v in prep['source_origins'].values():assert sha(Path(v['path']))==v['sha256']
resolved=read(D/'resolved-import-artifacts.json');assert not resolved['missing'] and len(resolved['rows'])==r['actual_imported_modules']==2067
for v in resolved['rows']:assert sha(Path(v['artifact']))==v['sha256']==i['files'][v['artifact']]
assert i['LEAN_PATH']==str(D/'imports') and len(prep['modules'])==11 and 'NativeJointComputationRules' not in prep['modules']
raw=read(D/'full-graph.json');g={x['name']:x for x in raw};assert len(raw)==len(g)==2055 and all(x['kind']!='missing' for x in raw)
edges={n:set(x['dependencies'])|set(x['type_references'])|set(x['body_references']) for n,x in g.items()};assert all(s<=g.keys() for s in edges.values())
extra={n:sorted(edges[n]-set(x['dependencies'])) for n,x in g.items() if edges[n]-set(x['dependencies'])};assert extra=={'Quot.mk':['Quot'],'Quot.lift':['Eq','Quot']}
assert not any(x['module'].startswith(('Mathlib','Drk')) for x in raw)
owned=read(D/'owned-axioms.json')['rows'];names={x['name'] for x in owned};assert len(names)==len(owned)==1174 and names==set(read(D/'compiled-inventory.json'))
assert names=={x['name'] for x in read(D/'owned-expression-fingerprints.json')}
axes={n for n,x in g.items() if x['kind']=='axiom'};assert axes=={'propext','Quot.sound'}
gates=read(D/'all-owned-route-gates.json');spec=read(D/'route-specs.json');routes=read(D/'routes.json');assert set(gates)==names and set(spec)==set(routes) and len(spec)==32
closures={}
for x in owned:
 n=x['name'];seen=set();todo=[n]
 while todo:
  k=todo.pop()
  if k not in seen:seen.add(k);todo.extend(edges[k])
 closures[n]=seen;expected=axes&seen;assert expected==set(x['builtin_axioms'])==set(x['memoized_axioms']) and x['equal'];assert x['module'] in prep['modules'] and g[n]['module']==x['module'] and g[n]['kind']==x['kind'];assert not {'sorryAx','Classical.choice'}&seen
 gate=gates[n];assert gate['full_dependency_count']==len(seen) and gate['axioms']==sorted(expected)
 if x['module']!='NativeJointBooleanCountermodel':assert not any(g[k]['module'] in {'NativeJointSentence','NativeJointBooleanCountermodel'} for k in seen)
for n,s in spec.items():
 assert set(s['required'])<=closures[n] and set(s['direct_body'])<=set(g[n]['body_references'])
 assert routes[n]['full_dependency_count']==len(closures[n]) and routes[n]['required_present']==s['required'] and routes[n]['direct_body_present']==s['direct_body']
 if s['empty_axioms_required']:assert not axes&closures[n]
summary=read(D/'summary.json');dist=dict(Counter(','.join(sorted(x['builtin_axioms'])) or '[]' for x in owned));assert dist==summary['axiom_distribution']=={'[]':1107,'propext':36,'Quot.sound,propext':31};assert sum(x['kind']=='theorem' for x in owned)==summary['owned_theorems']==668
for n,paths in read(D/'axiom-paths.json').items():
 for target,chain in paths.items():
  cur=n
  for e in chain:assert e['from']==cur and e['to'] in edges[cur];cur=e['to']
  assert cur==target
files=['Audit.lean','run.py','inputs.json','result.json','check_routes.py','summary.json','owned-axioms.json','full-graph.json','all-owned-route-gates.json','route-specs.json','routes.json','preparation.json','owned-expression-fingerprints.json','axiom-paths.json']
peer=J/'reviews/generic-codec-countermodel-source-review.json';assert sha(peer)=='5109cc0074742cd041e263fc0d8721895a0e3a0623e3faaf0fd2c54fb6ec44d2'
report={'status':'passed-independent-generic-auditor-policy-review','unresolved':[],'reviewed_sha256':{str((D/n).relative_to(R)):sha(D/n) for n in files},'review_helper_sha256':sha(Path(__file__)),'source_peer_review':{'path':str(peer.relative_to(R)),'sha256':sha(peer)},'scope':'Static collector/runner/policy review and independent Python replay; no duplicate Lean audit. Exact11 generic modules only, excluding ComputationRules and newer extensible prototypes.','bound_files_rehashed':len(i['files']),'actual_imported_primary_artifacts_bound':2067,'owned_count':1174,'owned_theorems':668,'full_graph_nodes':2055,'all_owned_routes':1174,'selected_routes':32,'axiom_distribution':dist,'no_mathlib_or_drk':True,'no_classical_choice':True,'semantic_axioms_retained':['propext','Quot.sound'],'findings':['The collector measures every actual owner of eleven modules, including generated names.','Builtin AX and checked-expression memo propagation agree for all1174; independent graph traversal agrees.','Policy traverses union of TYPE/BODY and inductive edges, explicitly adding Quot.mk/Quot.lift type edges omitted by builtin axiom convention.','All noncountermodel owners exclude actual target sentence and countermodel modules.','Computational checking/codec endpoints have empty AX; semantic/correspondence proofs retain their measured axioms.','Expression fingerprints are bounded diagnostics only; they are not raw-expression preservation evidence.','Full actual sentence is refuted only in the lawless Boolean scalar model, not in the complex datum.','Initial killed reprStr export and two route harness failures remain historical, not successful audits.'],'main_files_modified':False}
p=O/'generic-audit-independent-review.json';p.write_text(json.dumps(report,indent=2)+'\n');print(p,sha(p))
