from pathlib import Path
from collections import Counter
import json,hashlib
A=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal'];assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows) and all(v['kind']!='missing' for v in rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(es<=g.keys() and es==set(g[n]['dependencies']) for n,es in edges.items())
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in {'NativeJointOperatorIntertwining','NativeJointActualOperatorNonfield'}}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound','Classical.choice'}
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
 if row['module']=='NativeJointOperatorIntertwining':
  assert not axes&c
  assert not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
P='Concise.NativeJointActualOperatorNonfield.';I='Concise.NativeJointOperatorIntertwining.';B='Concise.NativeJointOperatorScalarsCounterexample.';F='Concise.NativeJointOperatorFieldBoundary.'
required={
 I+'action_intertwines':[I+'Compatible.map_add',I+'Compatible.map_neg',I+'Compatible.map_turn'],
 I+'reflects_equivalence':[I+'action_intertwines'],
 P+'integerEmbedding':[P+'embed',P+'actualTurn',B+'latticeQuarterTurn'],
 P+'actualTurn':['Concise.NativeJointOperatorScalarsMeaning.canonicalQuarterTurn','Concise.NativeJointSentenceMeaning.complexOps','Concise.NativeJointComplexRules.interpretation'],
 P+'action_on_integer_lattice':[P+'integerEmbedding',I+'action_intertwines'],
 P+'every_generated_action_preserves_lattice':[P+'action_on_integer_lattice'],
 P+'no_word_inverse_of_two':[I+'reflects_equivalence',P+'embed_injective',B+'two_has_no_generated_inverse',B+'doubling_has_no_right_inverse'],
 P+'actual_two_ne_zero':[F+'two_ne_zero',P+'embed_injective',I+'reflects_equivalence'],
 P+'actual_two_has_no_inverse':[P+'no_word_inverse_of_two'],
 P+'actual_nonzero_nonunit_exists':[P+'actual_two_ne_zero',P+'actual_two_has_no_inverse'],
 P+'full_point_space_allows_halving':[P+'half','add_halves'],
 P+'halving_not_generated':[P+'actual_two_has_no_inverse',P+'full_point_space_allows_halving','Concise.NativeJointOperatorScalarsQuotient.action_faithful'],
}
routes={}
for n,req in required.items():
 c=closure(n);assert set(req)<=c,(n,set(req)-c);routes[n]={'required_present':req,'axioms':sorted(axes&c),'dependency_count':len(c)}
s={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),'graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'actual_imported_modules':r['actual_imported_modules'],'imported_drk_theorems_monitored':len(H),'all_owned_old_drk_theorem_suppliers_absent':True,'modules':{m:{'owners':sum(v['module']==m for v in owned.values()),'theorems':sum(v['module']==m and v['kind']=='theorem' for v in owned.values()),'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values() if v['module']==m))} for m in sorted(set(v['module'] for v in owned.values()))},'audit_result_sha256':sha(A/'result.json'),'audit_inputs_sha256':sha(A/'inputs.json'),'selected_routes':len(routes),'scope':'Integer lattice invariance for the exact complex phase-one companion proves nonzero2 is not invertible in its generated operator quotient ring. Halving exists on the ambient complex point space and is proved absent from the generated ring. This identifies a missing enlargement toward geometric division, not a contradiction of CH²/CP² geometry or an impossibility of foundational reconstruction.','remaining':'Actual complex substrate, previously checked point-group/J facts and standard3 retained; only generic intertwining core is Init-only AX[].','main_written':False,'original_written':False}
for f,o in [('routes.json',routes),('summary.json',s)]:assert not (A/f).exists();(A/f).write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(s,indent=2))
