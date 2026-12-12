"""Full ownership, exact supplier and computation-source gates for the extension."""
from pathlib import Path
from collections import Counter
import hashlib,json
A=Path(__file__).resolve().parent;D=A.parent;J=D.parent
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,x):
 assert not p.exists(),p
 p.write_text(json.dumps(x,indent=2)+'\n')
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0
assert r['all_bound_files_unchanged'] and r['sidecar_hashes_and_absences_unchanged'] and r['import_sets_equal']
assert r['inputs_sha256']==sha(A/'inputs.json')
inputs=read(A/'inputs.json');pins=inputs['files']
for p,h in pins.items():assert sha(Path(p))==h,p
roots=[Path(p) for p in inputs['LEAN_PATH'].split(':')]+[Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/lib/lean')]
assert all('/physics/fpl/v2' not in str(p) for p in roots)
imports=read(A/'resolved-imports.json');assert len(imports)==r['actual_imported_modules']
assert {x['module'] for x in imports}==set(read(A/'imported-modules.json'))
for row in imports:
 rel=Path(row['module'].replace('.','/')+'.olean');p=next(root/rel for root in roots if (root/rel).is_file())
 assert str(p)==row['artifact'] and sha(p)==row['sha256']==pins[str(p)]
sidecars=read(A/'import-sidecars.json');assert len(sidecars)==4*len(imports)
for row in sidecars:
 p=Path(row['path']);assert p.is_file()==row['exists'],p
 if row['exists']:assert sha(p)==row['sha256']==pins[str(p)]
cohort=read(D/'source-cohort.json')
for mod,row in cohort['modules'].items():
 B=D/row['build'];b=read(B/'result.json');assert b['exit_code']==0 and b['bound_inputs_unchanged']
 assert b['inputs_sha256']==sha(B/'inputs.json')==row['build_inputs_sha256']
 assert sha(B/'result.json')==row['build_result_sha256']
 assert sha(D/(mod+'.lean'))==sha(B/'source.lean')==row['source_sha256']==b['source_sha256']
 assert sha(D/(mod+'.olean'))==row['artifact_sha256']==b['artifact_sha256']
 for p,h in read(B/'inputs.json')['files'].items():assert sha(Path(p))==h,p
raw=read(A/'full-graph.json');g={r['name']:r for r in raw};assert len(raw)==len(g)
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()}
assert all(v['kind']!='missing' for v in g.values())
assert all(deps<=g.keys() for deps in edges.values())
assert all(set(v['type_references'])|set(v['body_references'])<=set(v['dependencies']) for v in g.values())
o={r['name']:r for r in read(A/'owned-axioms.json')['rows']}
assert set(o)==set(read(A/'compiled-inventory.json'))
assert set(o)=={n for n,v in g.items() if v['module'] in cohort['modules']}
assert len(o)==164 and sum(v['kind']=='theorem' for v in o.values())==94
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes=={'propext','Quot.sound','Classical.choice'}
hist={r['name'] for r in read(A/'imported-drk-theorem-inventory.json')}
expected_hist={
 'Drk.FPL.CarriedAnchorFrame.companion._proof_1','Drk.FPL.CarriedAnchorFrame.companion_normSq',
 'Drk.FPL.CarriedAnchorFrame.companion_orthogonal','Drk.FPL.CarriedAnchorFrame.frame_unitary',
 'Drk.FPL.CompactHomogeneousReturn.lift._proof_1','Drk.FPL.CompactHomogeneousReturn.lift_inverse',
 'Drk.FPL.CompactHomogeneousReturn.lift_smul','Drk.FPL.CompactHomogeneousReturn.toCarrier._proof_1',
 '_private.Drk.Papers.NoFreeParameters.CarriedAnchorFrame.0.Drk.FPL.CarriedAnchorFrame.coordinate_unit',
 '_private.Drk.Papers.NoFreeParameters.CompactHomogeneousReturn.0.Drk.FPL.CompactHomogeneousReturn.lift_tail'}
C='Concise.NativeJointIncidenceOperatorCore.';W=C+'Word.';Q='Concise.NativeJointIncidenceOperatorQuotient.'
M='Concise.NativeJointIncidenceOperatorMeaning.';I='Concise.NativeJointIncidenceHalvingMeaning.'
O='Concise.NativeJointOperatorScalarsQuotient.';G='Concise.NativeJointOperatorScalarsCore.'
N='Concise.NativeJointActualOperatorNonfield.'
requirements={
 W+'two_mul_half':[C+'Halving.doubles'],W+'half_mul_two':[C+'Halving.additive',C+'Halving.doubles'],
 W+'commutes_turn':[C+'Halving.commutes_turn',W+'rec'],
 W+'commutes_halving':[C+'Halving.commutes_turn',C+'Halving.additive',W+'rec'],
 W+'act_commute':[W+'commutes_turn',W+'commutes_halving',W+'act_additive'],
 W+'embed_action':[G+'ScalarWord.rec',G+'ScalarWord.act',W+'embed'],
 W+'embed_respects':[W+'embed_action'],W+'embed_reflects':[W+'embed_action'],
 Q+'embed':[W+'embed','Quotient.lift'],Q+'embed_action':[W+'embed_action'],
 Q+'embed_injective':[O+'action_faithful',Q+'embed_action'],
 Q+'two_mul_half':[W+'two_mul_half','Quotient.sound'],Q+'half_mul_two':[W+'half_mul_two','Quotient.sound'],
 M+'incidenceHalf':[C+'Halving.mk',I+'halving',I+'halving_additive',I+'halving_doubles_to_identity'],
 M+'incidenceHalf._proof_1':[I+'halving_commutes_actual_turn'],
 M+'inclusion_injective':[Q+'embed_injective'],M+'constructedHalf_action':[Q+'act',M+'constructedHalf'],
 M+'constructedTwo_nonzero':[N+'actual_two_ne_zero',M+'inclusion_injective'],
 M+'two_has_constructed_inverse':[Q+'two_mul_half'],M+'constructed_inverse_two':[Q+'half_mul_two'],
 M+'half_not_in_old_image':[I+'incidence_halving_not_generated',Q+'embed_action',M+'constructedHalf_action'],
 M+'incidence_extends_ring_with_inverse_two':[M+'inclusion_injective',M+'constructedTwo_nonzero',M+'two_has_constructed_inverse',M+'half_not_in_old_image']}
ringlaws=['add_assoc','add_comm','zero_add','add_zero','neg_add','add_neg','mul_assoc','mul_comm','one_mul','mul_one','zero_mul','mul_zero','mul_add','add_mul']
for n in ringlaws+['imag_square','imag_inverse']:requirements[Q+n]=[W+n,'Quotient.sound']
for n in ['zero','one','imag','neg','add','mul']:requirements[Q+'embed_'+n]=[Q+'embed']
assert set(requirements)<=o.keys()
for n,req in requirements.items():assert set(req)<=set(g[n]['body_references']),(n,req)
# These model-theorem providers would bypass the intended incidence-generated route.
forbidden_prefixes=('Concise.NativeJointSpecificationCertificate.','Concise.NativeJointSpecificationMeaning.',
 'Concise.NativeJointHalvingGuardDiagnostic.','Concise.NativeJointMemberScalarBridge.',
 'Concise.NativeJointReflectionMembership.','Concise.NativeJointOperatorMembership.')
assert not any(n.startswith(forbidden_prefixes) for n in g)
accepted_suppliers={n for n in g if n.endswith('.accepted') or n.endswith('.code_accepted')}
quarterturn_acceptance='Concise.NativeJointQuarterTurnCertificate.accepted'
assert accepted_suppliers=={quarterturn_acceptance}
routes={}
for name,row in o.items():
 closure=set();todo=[name]
 while todo:
  n=todo.pop()
  if n not in closure:closure.add(n);todo.extend(edges[n])
 actual=axes&closure
 assert row['equal'] and actual==set(row['builtin_axioms'])==set(row['memoized_axioms']),name
 if row['module']=='NativeJointIncidenceOperatorCore':expected=set()
 elif row['module']=='NativeJointIncidenceOperatorQuotient':
  expected=set() if name in {Q+n for n in ['Scalar','ofWord','zero','one','imag','half']} else ({'propext'} if name in {Q+'zero_ne_one',Q+'imag_ne_zero'} else {'Quot.sound'})
 else:expected=axes
 assert actual==expected,(name,actual,expected)
 expected_accepted={quarterturn_acceptance} if row['module']=='NativeJointIncidenceOperatorMeaning' else set()
 assert accepted_suppliers & closure == expected_accepted,name
 old=expected_hist if row['module']=='NativeJointIncidenceOperatorMeaning' else set()
 assert hist&closure==old,(name,sorted(hist&closure))
 if row['module']!='NativeJointIncidenceOperatorMeaning':
  assert not any(g[n]['module'].startswith(('Mathlib','Drk')) for n in closure),name
  assert not any(n.startswith((M,I,N)) for n in closure),name
 else:
  assert 'Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted' in g[name]['type_references'],name
  required_incidence={I+'halving',I+'halving_commutes_actual_turn'}
  if name!=M+'incidenceHalf._proof_1':required_incidence|={I+'halving_additive',I+'halving_doubles_to_identity'}
  assert required_incidence<=closure,name
  assert not any(n.startswith('Classical.') for n in g[name]['body_references']),name
 routes[name]={'module':row['module'],'kind':row['kind'],'axioms':sorted(actual),'closure_count':len(closure),
   'direct_body_required':requirements.get(name,[]),'historical_suppliers_expected_present':sorted(old),
   'historical_suppliers_forbidden_absent':sorted(hist-old),'exact_inherited_accepted_suppliers':sorted(expected_accepted),'halving_or_fixed_joint_acceptance_provider_absent':True}
upstream={}
for folder in [J/'scalar-reconstruction/checkpoint',J/'operator-field-analysis/checkpoint',J/'incidence-halving/checkpoint']:
 mf=read(folder/'manifest.json')
 for name,h in mf['files'].items():assert sha(folder/name)==h,str(folder/name)
 upstream[str(folder/'manifest.json')]={'sha256':sha(folder/'manifest.json'),'files':len(mf['files'])}
summary={'status':'passed','owned_count':len(o),'owned_theorems':sum(v['kind']=='theorem' for v in o.values()),
 'full_graph_nodes':len(g),'union_edges':sum(map(len,edges.values())),'selected_routes':len(routes),'direct_body_routes':len(requirements),
 'actual_imported_modules':r['actual_imported_modules'],'actual_import_sidecar_present_count':r['sidecar_present_count'],
 'actual_import_sidecar_absent_count':r['sidecar_absent_count'],'axiom_distribution':dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in o.values())),
 'modules':{mod:{'owners':sum(v['module']==mod for v in o.values()),'theorems':sum(v['module']==mod and v['kind']=='theorem' for v in o.values()),'axiom_distribution':dict(Counter(','.join(sorted(v['builtin_axioms'])) or '[]' for v in o.values() if v['module']==mod))} for mod in cohort['modules']},
 'inputs_sha256':sha(A/'inputs.json'),'audit_result_sha256':sha(A/'result.json'),'source_cohort_sha256':sha(D/'source-cohort.json'),
 'exact_permitted_old_drk_theorem_suppliers':sorted(expected_hist),'imported_drk_theorems_monitored':len(hist),
 'upstream_checkpoints':upstream,'source_admission_retained':True,'literal_incidence_halving_generator':True,
 'faithful_old_ring_embedding':True,'proper_enlargement_in_actual_model':True,'inverse_two_constructed':True,
 'core_mathlib_free':True,'quotient_mathlib_free':True,'native_halving_certificate':False,'scalar_field_reconstructed':False,
 'native_rules_changed':False,'inherited_quarterturn_accepted_supplier':quarterturn_acceptance,'halving_or_fixed_joint_acceptance_provider_absent':True,'scope':'A generated operator ring with an explicit commuting halving generator; its quotient contains the old ring faithfully. The model-level generator is literal carried incidence halving, yielding nonzero invertible two and a proper enlargement. Point group, admitted state, calibrated complex comparison and standard semantic foundations remain; no native closed halving certificate or general field is claimed.',
 'main_written':False,'original_written':False}
write(A/'routes.json',routes);write(A/'summary.json',summary);print(json.dumps(summary,indent=2))
