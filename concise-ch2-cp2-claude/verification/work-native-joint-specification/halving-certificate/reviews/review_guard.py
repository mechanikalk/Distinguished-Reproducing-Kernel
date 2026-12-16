from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent.parent;A=D/'diagnostic-audit';B=D/'diagnostic-build-1';J=D.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
reviewed={}
def bind(p): reviewed[str(p)]=sha(p)
for p in [*A.iterdir(),*B.iterdir(),D/'source-cohort.json',D/'build.py',D/'freeze_diagnostic.py',D/'NativeJointHalvingGuardDiagnostic.lean',D/'NativeJointHalvingGuardDiagnostic.olean',Path(__file__)]:
 if p.is_file():bind(p)
counts={}
for label,folder in [('strict',B),('audit',A)]:
 inp=read(folder/'inputs.json');res=read(folder/'result.json');assert sha(folder/'inputs.json')==res['inputs_sha256'] and res['exit_code']==0
 for p,h in inp['files'].items():assert sha(Path(p))==h,p
 counts[label+'_pins_rehashed']=len(inp['files'])
assert read(B/'result.json')['bound_inputs_unchanged']
assert sha(B/'source.lean')==sha(D/'NativeJointHalvingGuardDiagnostic.lean')==read(B/'result.json')['source_sha256']
assert sha(B/'helper.py')==sha(D/'build.py')
assert sha(D/'NativeJointHalvingGuardDiagnostic.olean')==read(B/'result.json')['artifact_sha256']
co=read(D/'source-cohort.json')['modules'];assert set(co)=={'NativeJointHalvingGuardDiagnostic'}
c=co['NativeJointHalvingGuardDiagnostic'];assert c['source_sha256']==sha(D/'NativeJointHalvingGuardDiagnostic.lean') and c['artifact_sha256']==sha(D/'NativeJointHalvingGuardDiagnostic.olean')
assert c['build_result_sha256']==sha(B/'result.json') and c['build_inputs_sha256']==sha(B/'inputs.json')
actual=read(A/'imported-modules.json');assert len(actual)==len(set(actual))==2071 and not any(n.startswith(('Mathlib','Drk')) for n in actual)
roots=[Path(p) for p in read(A/'inputs.json')['LEAN_PATH'].split(':')]
resolved=read(A/'resolved-import-artifacts.json');assert not resolved['missing'];rr={v['module']:v for v in resolved['rows']};assert set(rr)==set(actual)
paths=set()
for n in actual:
 rel=Path(n.replace('.','/')+'.olean');p=next(r/rel for r in roots if (r/rel).is_file());assert str(p)==rr[n]['artifact'] and sha(p)==rr[n]['sha256'];paths.add(str(p))
side=read(A/'import-sidecars.json');ss={v['path']:v for v in side};assert len(ss)==len(side)
for row in side:
 p=Path(row['path']);assert p.is_file()==row['exists']
 if row['exists']:assert sha(p)==row['sha256']
actualside=[]
for path in paths:
 for ext in ['.olean.private','.olean.server','.ilean','.ir']:
  p=str(Path(path).with_suffix(ext));assert p in ss;actualside.append(ss[p])
assert len(actualside)==4*2071 and sum(v['exists'] for v in actualside)==8192
raw=read(A/'full-graph.json');g={r['name']:r for r in raw};assert len(g)==len(raw)==870
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()};assert sum(map(len,edges.values()))==6924
assert all(e<=g.keys() and e==set(g[n]['dependencies']) for n,e in edges.items());assert not any(r['kind'] in ['missing','axiom'] for r in g.values())
o={r['name']:r for r in read(A/'owned-axioms.json')['rows']};assert set(o)==set(read(A/'compiled-inventory.json'))=={n for n,r in g.items() if r['module']=='NativeJointHalvingGuardDiagnostic'};assert len(o)==25 and sum(r['kind']=='theorem' for r in o.values())==13
assert not any(r['module'].startswith(('Mathlib','Drk')) for r in g.values())
assert not any(n in g for n in ['Concise.NativeJointOperatorCertificate.accepted','Concise.NativeJointOperatorCertificate.certificate','Concise.NativeJointQuarterTurnCertificate.accepted','Concise.NativeJointQuarterTurnCertificate.add_accepted'])
routes=read(A/'routes.json');assert set(routes)==set(o)
for n,row in o.items():
 assert row['equal'] and row['builtin_axioms']==row['memoized_axioms']==[]
 s=set();todo=[n]
 while todo:
  p=todo.pop()
  if p not in s:s.add(p);todo.extend(edges[p])
 route=routes[n];assert route['dependency_count']==len(s) and route['axioms']==[];assert set(route['required_direct_type_or_body_references'])<=edges[n]
s=read(A/'summary.json');assert s['status']=='passed' and s['owned_count']==25 and s['owned_theorems']==13
for f in ['closed_halving_acceptance_proved','closed_halving_member_proved','literal_two_nonzero_native_proved','universal_nonprovability_claimed','new_inference_rule_added','new_scalar_hypothesis_added_to_closed_target']:assert s[f] is False
assert s['inputs_sha256']==sha(A/'inputs.json') and s['audit_result_sha256']==sha(A/'result.json')
for p in [J/'algebra/NativeJointScalarReflectionCore.lean',J.parents[1]/'Concise/NativeGeometryCore.lean']:bind(p)
report={'status':'passed','unresolved':[],'reviewed_files':reviewed,'checks':{**counts,'actual_imports_reresolved':2071,'actual_sidecars_present':8192,'actual_sidecars_absent':92,'owned':25,'theorems':13,'complete_graph_nodes':870,'union_edges':6924,'routes':25,'all_owned_axioms':[]},'source_findings':['Closed existential H target and proposed componentwise inv(1+1) left-multiplication witness are checked well formed/typed.','Normalization of inverse two requests exactly the literal two guard; empty-context lookup has no such guard.','Polynomial cross multiplication succeeds. Exact rational and ideal equality checks reject absent guard and accept explicitly supplied guard.','Typed reflection isSome rejects absent/unselected guard and accepts selection of the exact nonzero-two formula. This is a rule-construction positive control, not a closed proof of nonzero two.','The target includes additive/doubling/commutation obligations, but source claims no accepted proof or datum member for that whole target.','No old operator/quarter-turn certificate acceptance is a proof supplier; imported witness/operator syntax is data only.'],'scope_limits':['Only exact tested guard routes are characterized; no universal nonprovability result.','No closed halving acceptance/member or native proof of literal-two nonzero is established.','No native inference rule or extra hypothesis in the closed target was added.','No Lean rebuild during independent review; current strict source/artifact/result/snapshots and full audit dependencies were independently rebound.']}
p=D/'reviews/foundation-status-independent-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(p),'sha256':sha(p),'checks':report['checks']}))
