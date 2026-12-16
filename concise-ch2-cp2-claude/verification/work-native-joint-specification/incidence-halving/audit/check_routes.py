from pathlib import Path
from collections import Counter
import json,hashlib
A=Path(__file__).resolve().parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal'];assert r['inputs_sha256']==sha(A/'inputs.json')
for p,h in read(A/'inputs.json')['files'].items():assert sha(Path(p))==h,p
rows=read(A/'full-graph.json');g={v['name']:v for v in rows};assert len(g)==len(rows) and all(v['kind']!='missing' for v in rows)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(es<=g.keys() and es==set(g[n]['dependencies']) for n,es in edges.items())
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert set(owned)==set(read(A/'compiled-inventory.json'))=={n for n,v in g.items() if v['module'] in {'NativeJointIncidenceHalving','NativeJointIncidenceHalvingMeaning'}}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound','Classical.choice'}
H={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')}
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
assert H&g.keys()==allowed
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
 assert H&c<=allowed
 assert not any(g[q]['module'].startswith(('NativeJointSpecificationCertificate','NativeJointSpecificationMeaning','NativeJointCompositional','NativeJointHalving')) for q in c)
P='Concise.NativeJointIncidenceHalving.';M='Concise.NativeJointIncidenceHalvingMeaning.';C='Concise.CarriedInterpretation.';F='Concise.NativeJointActualOperatorNonfield.'
required={
 P+'two':[C+'add',C+'one',C+'representativeAdd','Concise.CarriedArithmetic.stateAdd','Concise.ProjectiveArithmetic.Construction.eval'],
 P+'two_ne_zero':[P+'readout_two',C+'ne_zero_iff_readout'],
 P+'halve':[C+'division',C+'representativeDivision','Concise.ProjectiveReciprocal.divisionConstruction'],
 P+'halveRepresentative_literal':[P+'halveRepresentative','Concise.CarriedArithmetic.stateFrame','Concise.ProjectiveArithmetic.Construction.eval'],
 P+'halveRepresentative_valid':[C+'representativeDivision_valid','Concise.ProjectiveReciprocal.division_representatives_valid'],
 P+'readout_halve':[C+'readout_division','Concise.IncidenceReciprocalCoordinates.division_of_accepted','Concise.IncidenceReciprocalCore.division_accepted'],
 P+'halve_add':[P+'readout_halve',C+'readout_injective'],
 P+'halve_double':[P+'readout_halve',C+'readout_injective','add_halves'],
 P+'two_mul_half_one':[P+'readout_halve',P+'readout_two',C+'readout_mul'],
 M+'halving_eq_ambient':[M+'halveScalar_readout',P+'readout_halve',F+'half'],
 M+'halving_additive':[M+'halving_eq_ambient'],
 M+'halving_doubles_to_identity':[M+'halving_eq_ambient',F+'full_point_space_allows_halving'],
 M+'halving_commutes_actual_turn':[M+'halving_eq_ambient',F+'actualTurn'],
 M+'halving_commutes_exact_companion':[M+'halving_commutes_actual_turn','Concise.NativeJointQuarterTurnMeaning.QuarterTurn'],
 M+'incidence_halving_not_generated':[M+'halving_eq_ambient',F+'halving_not_generated',F+'actual_two_has_no_inverse'],
 M+'incidence_supplies_missing_operator':[M+'halving_additive',M+'halving_doubles_to_identity',M+'halving_commutes_actual_turn',M+'incidence_halving_not_generated'],
}
routes={}
for n,req in required.items():
 c=closure(n);assert set(req)<=c,(n,set(req)-c);routes[n]={'required_present':req,'axioms':sorted(axes&c),'dependency_count':len(c),'permitted_old_drk_theorems':sorted(H&c)}
s={'status':'passed','owned_count':len(owned),'owned_theorems':sum(v['kind']=='theorem' for v in owned.values()),'graph_nodes':len(g),'complete_union_edges':sum(map(len,edges.values())),'actual_imported_modules':r['actual_imported_modules'],'imported_drk_theorems_monitored':len(H),'exact_permitted_old_drk_theorem_suppliers':sorted(allowed),'modules':{m:{'owners':sum(v['module']==m for v in owned.values()),'theorems':sum(v['module']==m and v['kind']=='theorem' for v in owned.values()),'axiom_distribution':dict(Counter(','.join(v['builtin_axioms']) or '[]' for v in owned.values() if v['module']==m))} for m in sorted(set(v['module'] for v in owned.values()))},'audit_result_sha256':sha(A/'result.json'),'audit_inputs_sha256':sha(A/'inputs.json'),'selected_routes':len(routes),'scope':'Halving is literal carried join/meet division by incidence-constructed one+one. Its valid representative/readout/additivity/doubling and inverse2 are proved; coordinate readout commutes with the exact phase-one companion and is absent from its old integer-generated operator ring.','remaining':'Existing admitted state, calibrated complex projective frame, source lift/frame theorems and standard3 retained. This is a concrete geometric extension beyond the old ring, not construction of an admitted state, complete field, or closed native halving certificate.','main_written':False,'original_written':False}
for f,o in [('routes.json',routes),('summary.json',s)]:assert not (A/f).exists();(A/f).write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(s,indent=2))
