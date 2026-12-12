from pathlib import Path
import json,re,hashlib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-construction-validity';D=Q/'audit'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mods=['Concise.ConstructionValidityCore','Concise.ConstructionValiditySemantics','Concise.ConstructionValiditySolution']
C,S,U=mods
sources={m:Q/'candidate'/Path(m.replace('.','/')).with_suffix('.lean') for m in mods}
headers=[]
for m,p in sources.items():
 for kind,name in re.findall(r'^(?:noncomputable )?(def|theorem|inductive|structure)\s+([^\s{(:]+)',p.read_text(),re.M):
  headers.append({'name':m+'.'+name,'module':m,'kind':{'def':'definition','theorem':'theorem','inductive':'inductive','structure':'inductive'}[kind]})
old=['Concise.ProjectiveArithmetic.'+n for n in ['add_valid','neg_valid','sub_valid','mul_valid','arithmetic_valid']]
old+=['Concise.CarriedArithmetic.'+n for n in ['state_arithmetic_valid','state_add_model','state_neg_model','state_sub_model','state_mul_model']]
for module in ['Concise.IncidenceSolution','Concise.SignedIncidenceSolution']:
 old += [module+'.'+n for n in ['carried_coordinates_of_formulas','carried_coordinates_of_accepted','coordinates_of_member','coordinates_in_history','solution_member_history']]
fixed=[C+'.certificate',C+'.nodeCertificate']
ops=['addition','negation','subtraction','multiplication']
for op in ops:fixed += [C+'.'+op+'Certificate',C+'.'+op+'_accepted',S+'.'+op+'_certified',S+'.'+op+'_representatives']
fixed += [U+'.'+n for n in ['validityCoreCertificate','jointCoreCertificate','jointCode','validityCore_accepted','jointCore_accepted','jointCode_accepted','solution_member','solution_member_history']]
for module in ['Concise.SignedIncidenceSolution','Concise.IncidenceSolution']:
 fixed += [module+'.'+n for n in ['jointCoreCertificate','jointCode','jointCore_accepted','jointCode_accepted','solution_member','solution_member_history']]
for module,operations in [('Concise.IncidenceCertificateCore',['addition','multiplication']),('Concise.IncidenceNegSubCore',['negation','subtraction'])]:
 for op in operations:fixed += [module+'.'+op+'Certificate',module+'.'+op+'_accepted']
fixed+=['Concise.ProductSolution.code_accepted']
route=[]
def add(name,required=(),arbitrary=False,group='core',direct=()):
 route.append({'root':name,'required':sorted(set(required)),'forbidden':sorted(set(old+(fixed if arbitrary else []))),
               'direct_body':list(direct),'arbitrary_fixed_supplier_free':arbitrary,'group':group})
add(C+'.formula_meaning',[C+'.formula',C+'.AllNodes'],True)
add(C+'.check_sound',[C+'.formula_meaning','Concise.CubicCheckerCore.check_sound'],True)
add(C+'.all_nodes_of_accepted',[C+'.check_sound'],True)
add(C+'.node_of_formula',['Concise.IncidenceCertificateCore.coordinate_of_truth',C+'.coordinate',C+'.unitPolynomial'],True)
add(C+'.all_balanced_of_formula',[C+'.node_of_formula',C+'.formula_meaning',C+'.allNodes_mono'],True)
for op in ops:add(C+'.'+op+'_accepted',[C+'.'+op+'Certificate',C+'.'+op+'Formula',C+'.certificate',C+'.nodeCertificate'])
add(C+'.degenerate_join_rejected',[C+'.certificate',C+'.formula'])
base=[C+'.node_of_formula','Concise.IncidenceCertificateCore.coordinate_of_truth','Concise.IncidenceCoordinates.value_of_balanced','Concise.IncidenceCoordinates.construction_meaning',S+'.unit_value_ne_zero',S+'.coordinate_zero_of_vector_zero']
valid=base+[S+'.node_nonzero_of_formula',S+'.valid_of_all_nodes',C+'.formula_meaning']
add(S+'.unit_value_ne_zero',[C+'.unitPolynomial','Concise.IncidenceCoordinates.value'],True,'semantics')
add(S+'.coordinate_zero_of_vector_zero',[C+'.coordinate','Concise.IncidenceCoordinates.vectorValue'],True,'semantics')
add(S+'.node_nonzero_of_formula',base,True,'semantics')
add(S+'.valid_of_all_nodes',base+[S+'.node_nonzero_of_formula'],True,'semantics')
add(S+'.valid_of_formula',valid,True,'semantics')
add(S+'.valid_of_accepted',valid+[S+'.valid_of_formula','Concise.CubicCheckerCore.check_sound'],True,'semantics')
for op in ops:
 add(S+'.'+op+'_of_formula',valid+[S+'.valid_of_formula'],True,'semantics')
 add(S+'.'+op+'_of_accepted',valid+[S+'.'+op+'_of_formula','Concise.CubicCheckerCore.check_sound'],True,'semantics')
 add(S+'.'+op+'_certified',valid+[S+'.'+op+'_of_accepted',C+'.'+op+'_accepted',C+'.'+op+'Certificate'],False,'semantics-fixed')
 add(S+'.'+op+'_representatives',valid+[S+'.'+op+'_certified','Concise.ProjectiveArithmetic.valid_representatives'],False,'semantics-fixed')
add(S+'.valid_representatives_of_formula',valid+[S+'.valid_of_formula','Concise.ProjectiveArithmetic.valid_representatives'],True,'semantics')
add(S+'.valid_representatives_of_accepted',valid+[S+'.valid_representatives_of_formula','Concise.CubicCheckerCore.check_sound'],True,'semantics')
new_accept=[C+'.'+op+'_accepted' for op in ops]
add(U+'.validityCore_accepted',new_accept+[U+'.validityCoreCertificate'],False,'solution-fixed')
add(U+'.jointCore_accepted',new_accept+[U+'.validityCore_accepted','Concise.SignedIncidenceSolution.jointCore_accepted'],False,'solution-fixed')
add(U+'.jointCode_accepted',new_accept+[U+'.jointCore_accepted','Concise.ProductSolution.code_accepted'],False,'solution-fixed')
add(U+'.joint_formulas_of_accepted',[U+'.jointCoreFormula',C+'.formula',C+'.nodeFormula',C+'.coordinate',
 'Concise.CubicCheckerBridge.sentence_meaning','Concise.ConstructiveCertifiedSoundness.legacy_checked_sound'],True,'solution-arbitrary')
carried=valid+[S+'.'+op+'_of_formula' for op in ops]+['Concise.IncidenceCoordinates.addition_of_formula',
 'Concise.IncidenceCoordinates.multiplication_of_formula','Concise.IncidenceNegSubCoordinates.negation_of_formula',
 'Concise.IncidenceNegSubCoordinates.subtraction_of_formula','Concise.CarriedArithmetic.carried_construction']
add(U+'.carried_coordinates_of_formulas',carried,True,'solution-arbitrary')
add(U+'.carried_coordinates_of_accepted',carried+[U+'.joint_formulas_of_accepted',U+'.carried_coordinates_of_formulas'],True,'solution-arbitrary')
add(U+'.coordinates_of_member',carried+[U+'.carried_coordinates_of_accepted','Concise.SolutionMembership.proofMember_checked',U+'.storedCoordinate'],True,'solution-arbitrary')
add(U+'.coordinates_in_history',carried+[U+'.coordinates_of_member',U+'.stored_section',U+'.storedCoordinate_eq_origin',U+'.storedCoordinate_eq_nat','Concise.CarriedCertificate.member_at','Concise.CarriedCertificate.packet_at_eq_orbit'],True,'solution-arbitrary')
for name,req in [('storedCoordinate_eq_origin',['Concise.StoredFactorTransport.registerValues_readout']),('storedCoordinate_eq_nat',['Concise.StoredFactorTransport.packetValues_readout']),('stored_point_class',['Concise.CarriedInterpretation.readout_injective'])]:add(U+'.'+name,req,True,'solution-readout')
add(U+'.solution_member',new_accept+[U+'.jointCode_accepted','Concise.SolutionMembership.proofMember_iff'],False,'solution-existence')
add(U+'.solution_member_history',new_accept+carried+[U+'.solution_member',U+'.coordinates_in_history','Concise.MemberGeometry.packet_history'],False,'solution-existence')
assert len({r['root'] for r in route})==len(route)
(D/'source-headers.json').write_text(json.dumps(headers,indent=2)+'\n')
(D/'route-specs.json').write_text(json.dumps({'global_old_validity_forbidden':old,'fixed_suppliers_forbidden_on_arbitrary_routes':fixed,'generic_witness_selection_allowed':[C+'.chooseWitness',C+'.witnessAccepted',C+'.witnessCertificate'],'routes':route},indent=2)+'\n')
export=(R/'scripts/verification/ExportConciseDependencies.lean').read_text();memo=export[export.index('structure Node where'):export.index('def ownedModule')]
arr=lambda names:'#['+','.join('`'+n for n in names)+']'
headerlean='#['+',\n'.join('('+','.join(['`'+h['name'],'`'+h['module'],json.dumps(h['kind'])])+')' for h in headers)+']'
routeslean='#['+',\n'.join('('+','.join(['`'+x['root'],arr(x['required']),arr(x['forbidden']),arr(x['direct_body']),json.dumps(x['group']),str(x['arbitrary_fixed_supplier_free']).lower()])+')' for x in route)+']'
head='import Lean\n'+''.join('import '+m+'\n' for m in mods)+'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace ConstructionValidityAudit\nopen Lean\n'+memo
(D/'audit-generated-head.txt').write_text(head)
(D/'audit-generated-config.txt').write_text('def modules : Array Name := '+arr(mods)+'\ndef headers : Array (Name × Name × String) := '+headerlean+'\ndef oldForbidden : Array Name := '+arr(old)+'\ndef specs : Array (Name × Array Name × Array Name × Array Name × String × Bool) := '+routeslean+'\n')
(D/'source-inputs.json').write_text(json.dumps({'sources':{str(p.relative_to(R)):sha(p) for p in sources.values()},'artifacts':{str(p.with_suffix('.olean').relative_to(R)):sha(p.with_suffix('.olean')) for p in sources.values()},'memo_exact_text_sha256':hashlib.sha256(memo.encode()).hexdigest(),'headers':len(headers),'routes':len(route),'modules':mods},indent=2)+'\n')
print('Prepared',len(headers),'source headers and',len(route),'full dependency routes')
