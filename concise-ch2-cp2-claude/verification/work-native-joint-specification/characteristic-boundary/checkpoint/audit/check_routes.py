from pathlib import Path
from collections import Counter
import json,hashlib
A=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal'];assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows) and all(v['kind']!='missing' for v in rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(es<=g.keys() and es==set(g[n]['dependencies']) for n,es in edges.items())
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in {'NativeJointCharacteristicTwoBoundary'}}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound'}
assert not any(m.startswith(('Mathlib','Drk')) for m in read(A/'imported-modules.json'))
H={r['name'] for r in read(A/'imported-drk-theorem-inventory.json')};cache={}
def closure(n):
 if n not in cache:
  s=set();todo=[n]
  while todo:
   q=todo.pop()
   if q not in s:s.add(q);todo.extend(edges[q])
  cache[n]=s
 return cache[n]
for n,row in owned.items():
 c=closure(n);assert row['equal'] and set(row['builtin_axioms'])==set(row['memoized_axioms'])==axes&c
 assert not H&c,(n,H&c)
 assert not any(g[q]['module'].startswith(('NativeJointSpecificationCertificate','NativeJointSpecificationMeaning','NativeJointCompositional')) for q in c)
 assert not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
 if n not in {'Concise.NativeJointCharacteristicTwoBoundary.quotient_two_is_zero','Concise.NativeJointCharacteristicTwoBoundary.quotient_ring_nontrivial'}:assert not axes&c
P='Concise.NativeJointCharacteristicTwoBoundary.'
required={
 P+'pointGroup':['Bool.xor','Concise.NativeJointOperatorScalarsCore.PointGroup'],
 P+'quarterTurn':[P+'pointGroup','Concise.NativeJointOperatorScalarsCore.QuarterTurn'],
 P+'reflection':[P+'quarterTurn','Concise.NativeJointOperatorReflectionCore.Reflection'],
 P+'nonzero_point':[P+'pointGroup'],
 P+'generated_two_is_zero':[P+'twoWord',P+'doubling_is_zero'],
 P+'generated_ring_nontrivial':[P+'nonzero_point','Concise.NativeJointOperatorScalarsCore.ScalarWord.zero_ne_one'],
 P+'quotient_two_is_zero':[P+'generated_two_is_zero','Quot.sound'],
 P+'quotient_ring_nontrivial':[P+'nonzero_point','Concise.NativeJointOperatorScalarsQuotient.zero_ne_one'],
 P+'no_halving_map':[P+'doubling_is_zero',P+'nonzero_point'],
 P+'extracted_premises_do_not_force_halving':[P+'pointGroup',P+'quarterTurn',P+'reflection',P+'nonzero_point',P+'generated_two_is_zero',P+'no_halving_map'],
}
routes={}
for n,req in required.items():
 c=closure(n);assert set(req)<=c,(n,set(req)-c);routes[n]={'required_present':req,'axioms':sorted(axes&c),'dependency_count':len(c)}
s={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),'graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'actual_imported_modules':r['actual_imported_modules'],'zero_mathlib_or_drk_imports':True,'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values())),'audit_result_sha256':sha(A/'result.json'),'audit_inputs_sha256':sha(A/'inputs.json'),'selected_routes':len(routes),'scope':'Bool xor satisfies exact PointGroup, QuarterTurn, Reflection and nonzero-point requirements; its generated ring is nontrivial with two=zero, and no point map can halve. This is a countermodel to implication from that extracted premise subset only.','remaining':'No full CH²/CP² countermodel, no universal native-checker impossibility and no native inference change. Init inductive types/kernel retained; quotient statements use measured quotient axioms.','main_written':False,'original_written':False}
for f,o in [('routes.json',routes),('summary.json',s)]:assert not (A/f).exists();(A/f).write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(s,indent=2))
