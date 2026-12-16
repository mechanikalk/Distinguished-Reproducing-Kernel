from pathlib import Path
from collections import Counter
import json,hashlib
A=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal'];assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw);assert all(v['kind']!='missing' for v in raw)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(d<=g.keys() and d==set(g[n]['dependencies']) for n,d in edges.items())
a=read(A/'owned-axioms.json');owned={v['name']:v for v in a['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))
mods={'NativeJointOperatorReflectionCore','NativeJointOperatorReflectionQuotient','NativeJointOperatorReflectionMeaning','NativeJointOperatorFieldBoundary'}
assert set(owned)=={n for n,v in g.items() if v['module'] in mods};axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound','Classical.choice'}
cache={}
def closure(n):
 if n not in cache:
  s=set();todo=[n]
  while todo:
   q=todo.pop()
   if q not in s:s.add(q);todo.extend(edges[q])
  cache[n]=s
 return cache[n]
for n,v in owned.items():
 c=closure(n);assert v['equal'] and set(v['builtin_axioms'])==set(v['memoized_axioms'])==axes&c
 if v['module']=='NativeJointOperatorReflectionCore':assert not axes&c
 if v['module']!='NativeJointOperatorReflectionMeaning':assert not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
 assert not any(g[q]['module'].startswith('Drk') for q in c)
 assert not any(g[q]['module'].startswith(('NativeJointSpecification','NativeJointCompositional')) for q in c)
P='Concise.NativeJointOperatorReflection';C=P+'Core.';Q=P+'Quotient.';M=P+'Meaning.';F='Concise.NativeJointOperatorFieldBoundary.'
required={
 C+'conjugate_respects':[C+'conjugate_action',C+'Reflection.anti_commute'],
 C+'conjugate_involutive':[C+'conjugate_action',C+'Reflection.involutive'],
 Q+'star':[C+'conjugate_respects'],
 Q+'star_action':[C+'conjugate_action'],
 Q+'star_involutive':[C+'conjugate_involutive'],
 Q+'star_mul':[C+'conjugate_mul',C+'conjugate_respects'],
 Q+'star_imag':[C+'conjugate_imag'],
 M+'actual_reflection_anticommutes':[M+'actualReflection',M+'pointReflection'],
 M+'operator_conjugate_action':[Q+'star_action',M+'actualReflection','Concise.NativeJointOperatorScalarsMeaning.actualQuarterTurn','Concise.NativeJointQuarterTurnMeaning.square','Concise.NativeJointQuarterTurnMeaning.additive'],
 M+'operator_conjugate_imag':[Q+'star_imag',M+'actualReflection'],
 F+'quotient_two_has_no_inverse':['Concise.NativeJointOperatorScalarsCounterexample.two_has_no_generated_inverse','Concise.NativeJointOperatorScalarsCounterexample.doubling_has_no_right_inverse'],
 F+'nonzero_nonunit_exists':[F+'quotient_two_ne_zero',F+'quotient_two_has_no_inverse'],
}
routes={}
for n,rs in required.items():
 c=closure(n);assert set(rs)<=c,(n,set(rs)-c);routes[n]={'required_present':rs,'axioms':sorted(axes&c),'dependency_count':len(c)}
s={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),'graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'audit_result_sha256':sha(A/'result.json'),'audit_inputs_sha256':sha(A/'inputs.json'),'actual_imported_modules':r['actual_imported_modules'],'sidecar_present_count':r['sidecar_present_count'],'sidecar_absent_count':r['sidecar_absent_count'],'modules':{m:{'owners':sum(v['module']==m for v in owned.values()),'theorems':sum(v['module']==m and v['kind']=='theorem' for v in owned.values()),'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values() if v['module']==m))} for m in sorted(mods)},'routes':routes,'scope':'Conjugation is constructed by reflecting generated point actions (KAK). Additive involutive K with KJ=-JK suffices to descend conjugation to the actual operator quotient and derive all star-ring laws. Exact companion K(x,y)=(x,-y) bridge proved, retaining ComplexInterpretation and point-group premises. Separate actual quotient countermodel contains nonzero2 with no inverse. No field/completeness, removal of point laws, or root-of-minus-one theorem in the original scalar syntax is claimed.','main_written':False,'original_written':False}
assert not (A/'summary.json').exists();(A/'summary.json').write_text(json.dumps(s,indent=2)+'\n');print(json.dumps(s,indent=2))
