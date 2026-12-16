from pathlib import Path
from collections import Counter
import json,hashlib
A=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal'];assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows) and all(v['kind']!='missing' for v in rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(es<=g.keys() and es==set(g[n]['dependencies']) for n,es in edges.items())
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in {'NativeJointHalvingUniquenessCore','NativeJointIncidenceHalvingUniqueness'}}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound','Classical.choice'}
old={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')}
allowed={
'Drk.FPL.CompactHomogeneousReturn.lift_smul',
'Drk.FPL.CarriedAnchorFrame.companion._proof_1',
'Drk.FPL.CompactHomogeneousReturn.toCarrier._proof_1',
'Drk.FPL.CompactHomogeneousReturn.lift._proof_1',
'Drk.FPL.CompactHomogeneousReturn.lift_inverse',
'Drk.FPL.CarriedAnchorFrame.frame_unitary',
'_private.Drk.Papers.NoFreeParameters.CompactHomogeneousReturn.0.Drk.FPL.CompactHomogeneousReturn.lift_tail',
'_private.Drk.Papers.NoFreeParameters.CarriedAnchorFrame.0.Drk.FPL.CarriedAnchorFrame.coordinate_unit',
'Drk.FPL.CarriedAnchorFrame.companion_normSq',
'Drk.FPL.CarriedAnchorFrame.companion_orthogonal',
}
assert old&g.keys()==allowed
cache={}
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
 assert old&c<=allowed
 if row['module']=='NativeJointHalvingUniquenessCore':
  assert not axes&c
  assert not any(g[q]['module'].startswith(('Mathlib','Drk')) for q in c)
 assert not any(g[q]['module'].startswith(('NativeJointSpecificationCertificate','NativeJointSpecificationMeaning','NativeJointCompositional','NativeJointHalvingGuardDiagnostic')) for q in c)
P='Concise.NativeJointHalvingUniquenessCore.';M='Concise.NativeJointIncidenceHalvingUniqueness.';H='Concise.NativeJointIncidenceHalvingMeaning.'
required={
 P+'doubling_injective':[P+'halve_double'],
 P+'halving_unique':[P+'doubling_injective'],
 P+'commutes_additive':[P+'doubling_injective'],
 P+'commutes_quarterTurn':[P+'commutes_additive','Concise.NativeJointOperatorScalarsCore.QuarterTurn.additive'],
 P+'any_halving_additive':[P+'halving_unique'],
 M+'incidence_halve_double':[P+'halve_double',H+'halving_additive',H+'halving_doubles_to_identity'],
 M+'incidence_doubling_injective':[P+'doubling_injective',H+'halving_additive',H+'halving_doubles_to_identity'],
 M+'incidence_halving_unique':[P+'halving_unique',H+'halving_additive',H+'halving_doubles_to_identity'],
 M+'incidence_halving_commutes_additive':[P+'commutes_additive',H+'halving_additive',H+'halving_doubles_to_identity'],
 M+'incidence_halving_commutes_companion':[P+'commutes_quarterTurn',P+'commutes_additive',H+'halving_additive',H+'halving_doubles_to_identity'],
 M+'any_actual_halving_additive':[P+'any_halving_additive',H+'halving_additive',H+'halving_doubles_to_identity'],
 M+'incidence_halving_agrees_across_frames':[M+'incidence_halving_unique',H+'halving_doubles_to_identity'],
}
assert not any(n in g for n in [H+'halving_commutes_actual_turn',H+'halving_commutes_exact_companion',H+'incidence_halving_not_generated','Concise.NativeJointActualOperatorNonfield.actual_two_ne_zero','Concise.NativeJointFixedPointFreeMeaning.actual_fixedPointFree'])
routes={}
for n,req in required.items():
 c=closure(n);assert set(req)<=c,(n,set(req)-c);routes[n]={'required_present':req,'axioms':sorted(axes&c),'dependency_count':len(c)}
s={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),'graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'actual_imported_modules':r['actual_imported_modules'],'imported_drk_theorems_monitored':len(old),'exact_permitted_old_drk_theorem_suppliers':sorted(allowed),'modules':{m:{'owners':sum(v['module']==m for v in owned.values()),'theorems':sum(v['module']==m and v['kind']=='theorem' for v in owned.values()),'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values() if v['module']==m))} for m in sorted(set(v['module'] for v in owned.values()))},'audit_result_sha256':sha(A/'result.json'),'audit_inputs_sha256':sha(A/'inputs.json'),'selected_routes':len(routes),'scope':'An additive right inverse of doubling is also a left inverse, giving injectivity and pointwise uniqueness of any halving map. It commutes with every additive point map; the literal incidence-halving construction instantiates existence from its established laws.','remaining':'Uniqueness is of one operation on the fixed point space, not of the whole datum or admitted state. Actual incidence instance retains calibration/complex-model/source-frame prerequisites. No native rule, field construction, or new existence assumption. Original coordinate-based J-commutation theorem is not a supplier.','main_written':False,'original_written':False}
for f,o in [('routes.json',routes),('summary.json',s)]:assert not (A/f).exists();(A/f).write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(s,indent=2))
