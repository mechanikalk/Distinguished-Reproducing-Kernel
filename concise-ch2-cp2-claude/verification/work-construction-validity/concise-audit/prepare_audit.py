from pathlib import Path
import json,hashlib,re
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Q=R/'verification/work-construction-validity';D=Q/'concise-audit'
read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pins=read(D/'source-inputs.json');headers=read(D/'source-headers.json')
private='_private.Concise.IncidenceValidity.0.Concise.IncidenceValidity.cross_nonzero_inputs'
headers.append({'name':private,'module':'Concise.IncidenceValidity','kind':'theorem','private_source_header':True})
(D/'all-source-headers.json').write_text(json.dumps(headers,indent=2)+'\n')
old=['Concise.ProjectiveArithmetic.'+x+'_valid' for x in ['add','neg','sub','mul']]+['Concise.ProjectiveReciprocal.'+x+'_valid' for x in ['reciprocal','division']]
fixed=[]
for module,ops in [('IncidenceCertificateCore',['addition','multiplication']),('IncidenceNegSubCore',['negation','subtraction']),('IncidenceReciprocalCore',['reciprocal','division'])]:
 for op in ops:fixed += ['Concise.'+module+'.'+op+'Certificate','Concise.'+module+'.'+op+'_accepted']
for module in ['IncidenceSolution','SignedIncidenceSolution','FieldIncidenceSolution']:
 fixed+=['Concise.'+module+'.'+n for n in ['jointCoreCertificate','jointCode','jointCore_accepted','jointCode_accepted']]
fixed+=['Concise.PowerCertificateCore.certificate','Concise.PowerCertificateCore.accepted','Concise.PowerCertificateSemantics.code','Concise.PowerCertificateSemantics.code_accepted','Concise.ProductSolution.code_accepted']
proposal=read(Q/'semantics/concise-preservation/gate-delta-validated.json')
routes=[]
def add(root,required=(),forbidden=(),group='new-bridge',diagnostic=False,old_path=None):
 routes.append({'root':root,'required':sorted(set(required)),'forbidden':sorted(set(forbidden)),'group':group,'diagnostic':diagnostic,'old_path':old_path})
N='Concise.IncidenceValidity.'
add(N+'valid_of_nonzero',[private],old+fixed)
add(N+'valid_iff_nonzero',[N+'valid_of_nonzero','Concise.ProjectiveArithmetic.Construction.valid_nonzero'],old+fixed)
add(private,[],old+fixed)
coordinates={x:'Concise.IncidenceCoordinates.'+x+'_of_formula' for x in ['addition','multiplication']}
coordinates.update({x:'Concise.IncidenceNegSubCoordinates.'+x+'_of_formula' for x in ['negation','subtraction']})
coordinates.update({x:'Concise.IncidenceReciprocalCoordinates.'+x+'_of_formula' for x in ['reciprocal','division']})
for op,target in coordinates.items():
 add(N+op+'_of_formula',[N+'valid_of_nonzero',target],old+fixed)
 add(N+op+'_of_accepted',[N+op+'_of_formula','Concise.CubicCheckerCore.check_sound'],old+fixed)
add(N+'division_valid_iff_of_formula',[N+'valid_iff_nonzero',coordinates['division']],old+fixed)
for row in proposal['rows']:
 assert not row['removed_old_forbiddens']
 add(row['root'],row['proposed_required'],row['proposed_forbidden'],'preserved-main-gate',False,row['path'])
# Check each directly replaced proof body in addition to all old main gates.
for mod,ops in [('IncidenceSolution',['addition','multiplication']),('SignedIncidenceSolution',['addition','multiplication','negation','subtraction'])]:
 required=[N+'valid_of_nonzero','Concise.CarriedArithmetic.carried_construction']+[N+op+'_of_formula' for op in ops]+[coordinates[op] for op in ops]
 add('Concise.'+mod+'.carried_coordinates_of_formulas',required,old+fixed,'replaced-proof')
 add('Concise.'+mod+'.solution_member_history',required+['Concise.'+mod+'.coordinates_in_history'],old,'existence-history')
for op in ['reciprocal','division']:
 add('Concise.FieldIncidenceSolution.carried_'+op+'_of_formula',[N+'valid_of_nonzero',N+op+'_of_formula',coordinates[op],'Concise.CarriedArithmetic.carried_construction'],old+fixed,'replaced-proof')
add('Concise.FieldIncidenceSolution.solution_member_history',[N+'valid_of_nonzero',N+'reciprocal_of_formula',N+'division_of_formula','Concise.FieldIncidenceSolution.coordinates_in_history'],old,'existence-history')
add('Concise.PowerCertificateSemantics.power_valid_of_formula',[N+'valid_of_nonzero','Concise.PowerCertificateSemantics.power_of_formula','Concise.ProjectiveArithmetic.numberPoint_ne_zero'],old+fixed+['Concise.PowerCertificateSemantics.valid_mulRecipe'],'replaced-proof')
add('Concise.PowerCertificateSolution.solution_member_history',[N+'valid_of_nonzero','Concise.PowerCertificateSemantics.power_valid_of_formula','Concise.PowerCertificateSolution.power_in_history'],old,'existence-history')
# These unchanged conditional transports retain Valid as a hypothesis; no invented new bridge requirement.
for mod,names in [('FrameCompletion',['completion_independent','add_completion_independent','neg_completion_independent','sub_completion_independent','mul_completion_independent','power_completion_independent']),('FrameCompletionExtension',['auxiliary_construction_independent','add_auxiliary_independent','neg_auxiliary_independent','sub_auxiliary_independent','mul_auxiliary_independent','power_auxiliary_independent']),('ProjectiveFrameCalibration',['construction_independent','add_independent','neg_independent','sub_independent','mul_independent','power_independent'])]:
 for name in names:add('Concise.'+mod+'.'+name,['Concise.CarriedArithmetic.construction_transport'],old,'conditional-transport')
for mod,names in [('PowerCertificateSemantics',['power_data','representativePower','representativePower_data']),('PowerCertificateSolution',['pointPower','representativePower_classOf','checked_pointPower','power_member_data'])]:
 for name in names:add('Concise.'+mod+'.'+name,[],old+fixed,'data-wrapper-diagnostic',True)
(D/'route-specs.json').write_text(json.dumps({'old_validity_suppliers':old,'fixed_certificate_suppliers':fixed,'proposal_sha256':sha(Q/'semantics/concise-preservation/gate-delta-validated.json'),'routes':routes},indent=2)+'\n')
def lname(name):
 if not any(part.isdecimal() for part in name.split('.')):return '`'+name
 expr='Name.anonymous'
 for part in name.split('.'):
  expr='(Name.num '+expr+' '+part+')' if part.isdecimal() else '(Name.str '+expr+' '+json.dumps(part)+')'
 return expr
arr=lambda names:'#['+','.join(lname(n) for n in names)+']' 
headerlean='#['+',\n'.join('('+','.join([lname(h['name']),lname(h['module']),json.dumps(h['kind'])])+')' for h in headers)+']'
routeslean='#['+',\n'.join('('+','.join([lname(x['root']),arr(x['required']),arr(x['forbidden']),json.dumps(x['group']),str(x['diagnostic']).lower()])+')' for x in routes)+']'
export=(R/'scripts/verification/ExportConciseDependencies.lean').read_text();memo=export[export.index('structure Node where'):export.index('def ownedModule')]
code='import Lean\nimport Concise\nimport Concise.IncidenceValidity\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace ConciseValidityAudit\nopen Lean\n'+memo+'\ndef modules : Array Name := '+arr(pins['modules'])+'\ndef headers : Array (Name × Name × String) := '+headerlean+'\ndef oldSuppliers : Array Name := '+arr(old)+'\ndef fixedSuppliers : Array Name := '+arr(fixed)+'\ndef specs : Array (Name × Array Name × Array Name × String × Bool) := '+routeslean+'\n'
oldtail=(Q/'audit/audit-tail.txt').read_text();start=oldtail.index('def reachable');end=oldtail.index('end ConstructionValidityAudit');code+=oldtail[start:end]
(D/'generated-head.txt').write_text(code)
print('Prepared',len(headers),'source headers',len(routes),'routes (including7 explicitly diagnostic wrappers)')
