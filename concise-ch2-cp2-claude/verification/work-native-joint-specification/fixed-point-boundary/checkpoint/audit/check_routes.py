from pathlib import Path
from collections import Counter
import json,hashlib
A=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal'];assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows) and all(v['kind']!='missing' for v in rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(es<=g.keys() and es==set(g[n]['dependencies']) for n,es in edges.items())
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in {'NativeJointFixedPointFreeCore','NativeJointFixedPointFreeQuotient','NativeJointFixedPointFreeMeaning'}}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound','Classical.choice'}
H={r['name'] for r in read(A/'imported-drk-theorem-inventory.json')};cache={}
allowed={'Drk.FPL.CarriedAnchorFrame.companion_orthogonal','Drk.FPL.CarriedAnchorFrame.companion._proof_1'}
assert H&g.keys()==allowed
assert not any(n in g for n in ['Concise.NativeJointActualOperatorNonfield.actual_two_ne_zero','Concise.NativeJointActualOperatorNonfield.no_word_inverse_of_two','Concise.NativeJointActualOperatorNonfield.integerEmbedding','Concise.NativeJointOperatorScalarsCounterexample.two_has_no_generated_inverse'])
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
 assert H&c<=allowed,(n,H&c)
 assert not any(g[q]['module'].startswith(('NativeJointSpecificationCertificate','NativeJointSpecificationMeaning','NativeJointCompositional')) for q in c)
 if row['module']=='NativeJointFixedPointFreeCore':
  assert not axes&c
  assert not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
 if row['module']=='NativeJointFixedPointFreeQuotient':
  assert axes&c=={'propext'}
  assert not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
P='Concise.NativeJointFixedPointFreeCore.';Q='Concise.NativeJointFixedPointFreeQuotient.';M='Concise.NativeJointFixedPointFreeMeaning.'
required={
 P+'no_two_torsion':[P+'FixedPointFree',P+'neg_eq_self_of_double_zero','Concise.NativeJointOperatorScalarsCore.QuarterTurn.square','Concise.NativeJointOperatorScalarsCore.QuarterTurn.additive'],
 P+'fixedPointFree_iff_no_two_torsion':[P+'no_two_torsion'],
 P+'generated_two_ne_zero':[P+'no_two_torsion'],
 P+'fixedPointFree_of_orthogonal_anisotropic':[P+'FixedPointFree'],
 P+'generated_two_ne_zero_of_pairing':[P+'generated_two_ne_zero',P+'fixedPointFree_of_orthogonal_anisotropic'],
 Q+'quotient_two_ne_zero':[P+'generated_two_ne_zero','Quotient.exact'],
 M+'companion_orthogonal':['Drk.FPL.CarriedAnchorFrame.companion_orthogonal','Concise.NativeJointActualOperatorNonfield.actualTurn'],
 M+'pairing_anisotropic':['Complex.normSq_eq_conj_mul_self','Complex.normSq_nonneg','Complex.normSq_eq_zero'],
 M+'actual_fixedPointFree':[M+'companion_orthogonal',M+'pairing_anisotropic',P+'fixedPointFree_of_orthogonal_anisotropic'],
 M+'actual_no_two_torsion':[M+'actual_fixedPointFree',P+'no_two_torsion'],
 M+'geometric_generated_two_ne_zero':[M+'actual_fixedPointFree',P+'generated_two_ne_zero','Concise.NativeJointOperatorScalarsMeaning.point_nonzero'],
 M+'geometric_quotient_two_ne_zero':[M+'actual_fixedPointFree',Q+'quotient_two_ne_zero','Concise.NativeJointOperatorScalarsMeaning.point_nonzero'],
}
routes={}
for n,req in required.items():
 c=closure(n);assert set(req)<=c,(n,set(req)-c);routes[n]={'required_present':req,'axioms':sorted(axes&c),'dependency_count':len(c),'permitted_source_theorems':sorted(H&c)}
s={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),'graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'actual_imported_modules':r['actual_imported_modules'],'imported_drk_theorems_monitored':len(H),'exact_permitted_old_drk_theorem_suppliers':sorted(allowed),'modules':{m:{'owners':sum(v['module']==m for v in owned.values()),'theorems':sum(v['module']==m and v['kind']=='theorem' for v in owned.values()),'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values() if v['module']==m))} for m in sorted(set(v['module'] for v in owned.values()))},'audit_result_sha256':sha(A/'result.json'),'audit_inputs_sha256':sha(A/'inputs.json'),'selected_routes':len(routes),'scope':'Init-only conditional equivalence: additive quarter-turn fixed-point-freeness iff no nonzero two-torsion. With a nonzero witness, generated two is nonzero. Orthogonality plus anisotropy suffices, and the actual positive complex point-pair instance is proved.','remaining':'Fixed-point-free/orthogonality/anisotropy remain explicit generic premises; actual model derives them from existing complex companion and positive real norm. No global indefinite homogeneous anisotropy, native nonzero-two certificate, field construction, or inference-rule change.','main_written':False,'original_written':False}
for f,o in [('routes.json',routes),('summary.json',s)]:assert not (A/f).exists();(A/f).write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(s,indent=2))
