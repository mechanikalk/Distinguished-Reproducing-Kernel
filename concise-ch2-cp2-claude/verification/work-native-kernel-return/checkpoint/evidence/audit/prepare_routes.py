from pathlib import Path
from collections import Counter,deque
import hashlib,json,re
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(D/'Audit-result.json');assert run['exit_code']==0 and run['bound_sources_artifacts_unchanged'] and '-DwarningAsError=true' in run['command']
assert run['inputs_sha256']==sha(D/'inputs.json')
for rel,h in read(D/'inputs.json')['files'].items():assert sha(R/rel)==h,rel
cohort=read(Y/'prototype-source-cohort-v2.json');assert sha(Y/'prototype-source-cohort-v2.json')==read(D/'inputs.json')['cohort_sha256']
G={r['name']:r for r in read(D/'full-graph.json')};ax=read(D/'owned-axioms.json');inventory=read(D/'compiled-inventory.json');owners={r['name']:r for r in ax['rows']}
assert len(owners)==len(inventory)==409 and set(owners)=={r['name'] for r in inventory}
assert {r['module'] for r in inventory}=={r['module'] for r in cohort['modules']}
assert all(r['equal'] and r['builtin_axioms']==r['memoized_axioms'] and set(r['builtin_axioms'])<={'propext','Quot.sound','Classical.choice'} for r in owners.values())
assert all(set(r['dependencies'])<=G.keys() and r['kind']!='missing' for r in G.values())
old={r['name'] for r in read(D/'historical-supplier-inventory.json')};assert len(old)==233
assert sum(r['module']=='Drk.Papers.NoFreeParameters.CarriedAnchorFrame' for r in read(D/'historical-supplier-inventory.json'))==16
membership=read(Y/'mapping-policy/membership-route-contract.json')
assert membership['ready_for_route_audit'] and membership['graph_sha256']==sha(D/'full-graph.json')
assert membership['historical_supplier_inventory_sha256']==sha(D/'historical-supplier-inventory.json')
specs=membership['routes'].copy();fixed=set(membership['fixed_suppliers'])
base_prefixes=['Drk.Logicality.NativeArithmetic.NFormula','Concise.ConstructiveCodecs.encodeNFormula','Concise.ConstructiveCodecs.decodeNFormula']
cache={}
def closure(n):
 if n not in cache:
  seen=set();todo=[n]
  while todo:
   a=todo.pop()
   if a in seen:continue
   seen.add(a);todo+=G[a]['dependencies']
  cache[n]=seen
 return cache[n]
def typed_path(root,target):
 seen={root};todo=deque([(root,[])])
 while todo:
  n,p=todo.popleft()
  if n==target:return p
  for dep in G[n]['dependencies']:
   if dep in seen:continue
   seen.add(dep);edge='TYPE' if dep in G[n]['type_references'] else 'BODY' if dep in G[n]['body_references'] else 'CONSTRUCTOR'
   todo.append((dep,p+[{'from':n,'edge':edge,'to':dep}]))
 return None
helper='Drk.FPL.CarriedAnchorFrame.companion._proof_1';scalar='Drk.FPL.KernelJetCarrier.overlap_zero_right'
allowed_old={n:set(s['diagnostic_expected_present']) for n,s in specs.items()}
labels={n:s.get('diagnostic_kind','none') for n,s in specs.items()}
frame_helpers=['returnMatrix','FullStatement','eval_u00','eval_u01','eval_u10','eval_u11','eval_returned','matrix_at_valuation_iff','problem_iff_full','full_of_accepted']
for n in frame_helpers:
 n='Concise.NativeFrameKernelMeaning.'+n;allowed_old[n]={helper};labels[n]='inherited-numeric-index-helper'
for n in ['matrix_meaning','problem_meaning','problem_packet_view']:
 n='Concise.NativeEqualityProblemInterpretation.'+n;allowed_old[n]={scalar};labels[n]='inherited-scalar-section-support'
for n in ['Member','ReproductiveProblemHolds']:
 n='Concise.NativeEqualityProblemMembership.'+n
 allowed_old[n]=set(specs['Concise.NativeEqualityProblemMembership.member_sound']['diagnostic_expected_present']);labels[n]='inherited-reproductive-basis-context'
# Fixed target certificates are confined to their constructors, computed acceptance,
# explicit whole_kernel specialization and target existence/history endpoints.
fixed_allowed={
 'Concise.NativeKernelReturnCore.overlapProof','Concise.NativeKernelReturnCore.certificate',
 'Concise.NativeKernelReturnCore.overlap_accepted','Concise.NativeKernelReturnCore.kernel_accepted',
 'Concise.NativeKernelReturnProblemCore.accepted',
 'Concise.NativeFrameKernelCore.overlapProof','Concise.NativeFrameKernelCore.certificate',
 'Concise.NativeFrameKernelCore.overlap_accepted','Concise.NativeFrameKernelCore.accepted',
 'Concise.NativeKernelReturnMeaning.whole_kernel'}
for mod in ['NativeKernelReturnMembership','NativeFrameKernelMembership']:
 fixed_allowed|={'Concise.'+mod+'.'+n for n in ['code','code_accepted','solution_member_of_source','solution_member','solution_member_history']}
owner_gates={};owner_rows=[]
for n,row in owners.items():
 reached=closure(n);expected=allowed_old.get(n,set())
 assert reached&old==expected,(n,'unapproved historical support',sorted(reached&old),sorted(expected))
 fixed_hit=reached&fixed
 assert n in fixed_allowed or not fixed_hit,(n,'unexpected fixed target supplier',sorted(fixed_hit))
 assert not [x for x in reached if any(x.startswith(p) for p in base_prefixes)],n
 core=row['module'] in cohort['core_modules']
 if core:
  assert row['builtin_axioms']==[]
  assert not [x for x in reached if G[x]['module'].startswith(('Mathlib.','Drk.'))],n
 owner_gates[n]={'module':row['module'],'kind':row['kind'],'axioms':sorted(row['builtin_axioms']),
  'forbidden':sorted(old|fixed),'forbidden_prefixes':base_prefixes,
  'diagnostic_expected_present':sorted(expected),'diagnostic_kind':labels.get(n,'none'),
  'fixed_certificate_independence':n not in fixed_allowed,'fixed_suppliers_expected_present':sorted(fixed_hit),
  'core_empty_axioms':core}
 owner_rows.append({'name':n,'module':row['module'],'kind':row['kind'],'passed':True,'full_dependency_count':len(reached),
  'historical_suppliers_reached':sorted(expected),'fixed_suppliers_reached':sorted(fixed_hit),
  'diagnostic_kind':labels.get(n,'none'),'fixed_certificate_independence':n not in fixed_allowed})
# Generic/core/meaning routes. Required direct references are intentional source-level calls.
def add(root,required,direct=None,group='native-kernel-generic'):
 assert root not in specs and root in owners,root
 gate=owner_gates[root];exp=gate['diagnostic_expected_present']
 specs[root]={'group':group,'required':required,'direct_body':required if direct is None else direct,
  'forbidden':gate['forbidden'],'forbidden_prefixes':base_prefixes,'diagnostic_expected_present':exp,
  'diagnostic_kind':gate['diagnostic_kind'],'diagnostic_only':bool(exp),
  'fixed_certificate_independence':gate['fixed_certificate_independence'],
  'fixed_suppliers_expected_present':gate['fixed_suppliers_expected_present']}
C='Concise.NativeEqualityCore.';S='Concise.NativeEqualitySemantics.';P='Concise.NativeEqualityProblemSemantics.'
add(C+'infer',[C+'lookup','Concise.NativeIdealCore.check',C+'unary',C+'binary',C+'join'])
add(C+'check',[C+'infer'])
add(S+'lookup_mem',[C+'lookup'])
add(S+'infer_sound',[S+'lookup_mem',S+'unary_sound',S+'binary_sound',S+'join_sound','Concise.NativeIdealSemantics.check_sound'])
add(S+'check_sound',[S+'infer_sound'])
add(S+'eval_kernel',[S+'eval_cube'])
add(P+'check_matrix_sound',[S+'check_sound'])
add(P+'check_sound',[P+'check_matrix_sound','Concise.NativeUniquePairSemantics.allParameters_of_forall'])
for stem,accepted in [('NativeKernelReturnCore','kernel_accepted'),('NativeFrameKernelCore','accepted')]:
 p='Concise.'+stem+'.';add(p+accepted,[p+'certificate',C+'check'],[],group='native-kernel-computed-certificate')
add('Concise.NativeKernelReturnProblemCore.accepted',['Concise.NativeKernelReturnCore.kernel_accepted'])
K='Concise.NativeKernelReturnMeaning.'
add(K+'eval_original',['Drk.FPL.KernelJetCarrier.overlap'],[],'native-kernel-meaning')
add(K+'eval_returned',['Drk.FPL.KernelJetCarrier.overlap'],[],'native-kernel-meaning')
add(K+'kernel_of_accepted',[S+'check_sound',S+'eval_kernel',K+'eval_returned',K+'eval_original',K+'premises_of_unitary'],group='native-kernel-meaning')
add(K+'whole_kernel_of_accepted',[K+'kernel_of_accepted'],group='native-kernel-meaning')
add(K+'whole_kernel',[K+'whole_kernel_of_accepted','Concise.NativeKernelReturnCore.kernel_accepted'],group='native-kernel-fixed-existence')
K='Concise.NativeKernelReturnProblemMeaning.'
add(K+'premises_iff_unitary',['Concise.NativeKernelReturnMeaning.premises_of_unitary'],group='native-kernel-meaning')
add(K+'matrix_at_valuation_iff',[K+'premises_iff_unitary',S+'eval_kernel','Concise.NativeKernelReturnMeaning.eval_returned','Concise.NativeKernelReturnMeaning.eval_original'],group='native-kernel-meaning')
add(K+'problem_iff_full',[K+'holds_iff_matrices',K+'matrix_realized',K+'matrix_at_valuation_iff'],group='native-kernel-meaning')
add(K+'full_of_accepted',[K+'problem_iff_full',P+'check_sound'],group='native-kernel-meaning')
K='Concise.NativeFrameKernelMeaning.'
add(K+'premises_iff',[K+'phase_unit_iff','Concise.NativeCompanionMeaning.coordinate_unit_iff'],group='native-frame-meaning')
add(K+'eval_returned',[K+'eval_u00',K+'eval_u01',K+'eval_u10',K+'eval_u11'],group='native-frame-meaning')
add(K+'matrix_at_valuation_iff',[K+'premises_iff',S+'eval_kernel',K+'eval_returned',K+'eval_original'],group='native-frame-meaning')
add(K+'problem_iff_full',[K+'holds_iff_matrices',K+'matrix_realized',K+'matrix_at_valuation_iff'],group='native-frame-meaning')
add(K+'full_of_accepted',[K+'problem_iff_full',P+'check_sound'],group='native-frame-meaning')
I='Concise.NativeEqualityProblemInterpretation.'
add(I+'matrix_meaning',['Concise.NativeUniquePairInterpretation.guards_meaning','Concise.NativeUniquePairInterpretation.equations_meaning','Concise.NativeGeometryInterpretation.term_meaning'],group='native-scalar-interpretation')
add(I+'problem_meaning',[I+'matrix_meaning','Concise.NativeUniquePairInterpretation.parameters_meaning'],group='native-scalar-interpretation')
add(I+'problem_packet_view',[I+'problem_meaning'],group='native-scalar-interpretation')
for r in read(Y/'codecs/routes.json')['routes']:add(r['root'],r['required'],r['direct_body'],'native-equality-codecs')
# Lean places these two simp premise rewrites in named proof auxiliaries.
# Retain the semantic premises in full required closure, and gate the actual
# direct auxiliary plus its own route to that premise.
auxiliary_direct_routes={
 'Concise.NativeKernelReturnProblemMeaning.matrix_at_valuation_iff':('Concise.NativeKernelReturnProblemMeaning.premises_iff_unitary','Concise.NativeKernelReturnProblemMeaning.matrix_at_valuation_iff._simp_1_4'),
 'Concise.NativeFrameKernelMeaning.matrix_at_valuation_iff':('Concise.NativeFrameKernelMeaning.premises_iff','Concise.NativeFrameKernelMeaning.matrix_at_valuation_iff._simp_1_3')}
for root,(required,aux) in auxiliary_direct_routes.items():
 assert required in specs[root]['required'] and required in closure(aux)
 specs[root]['direct_body']=[aux if n==required else n for n in specs[root]['direct_body']]
route_rows=[]
for n,s in specs.items():
 reached=closure(n);required=set(s['required']);direct=set(s['direct_body']);expected=set(s['diagnostic_expected_present'])
 assert required<=reached,(n,'missing required',sorted(required-reached))
 assert direct<=set(G[n]['body_references']),(n,'missing direct',sorted(direct-set(G[n]['body_references'])))
 assert set(s['forbidden'])&reached==expected|set(s.get('fixed_suppliers_expected_present',[])),(n,'retained exclusions differ')
 assert reached&old==expected,(n,'historical diagnostic differs')
 if s['fixed_certificate_independence']:assert not reached&fixed,n
 assert not [x for x in reached if any(x.startswith(p) for p in s['forbidden_prefixes'])]
 route_rows.append({'root':n,'group':s['group'],'passed':True,'full_dependency_count':len(reached),
  'required_present':sorted(required),'direct_body_required_present':sorted(direct),
  'historical_suppliers_reached':sorted(expected),'fixed_suppliers_reached':sorted(reached&fixed),
  'diagnostic_kind':s.get('diagnostic_kind','none'),'fixed_certificate_independence':s['fixed_certificate_independence'],
  'historical_paths':{x:typed_path(n,x) for x in sorted(expected)}})
headers=[]
for mod in cohort['modules']:
 for m in re.finditer(r'^(theorem|def|abbrev|structure|inductive)\s+(\w+)',(R/mod['source']).read_text(),re.M):
  kind,name=m.groups();n=mod['namespace']+'.'+name;expected_kind={'theorem':'theorem','def':'definition','abbrev':'definition','structure':'inductive','inductive':'inductive'}[kind]
  assert n in owners and owners[n]['module']==mod['module'] and owners[n]['kind']==expected_kind,(n,'source header differs')
  headers.append({'name':n,'source':mod['source'],'kind':expected_kind})
core=[r for r in owners.values() if r['module'] in cohort['core_modules']]
summary={'status':'passed','cohort_sha256':sha(Y/'prototype-source-cohort-v2.json'),'audit_result_sha256':sha(D/'Audit-result.json'),'inputs_sha256':sha(D/'inputs.json'),
 'graph_sha256':sha(D/'full-graph.json'),'owned_axioms_sha256':sha(D/'owned-axioms.json'),'membership_contract_sha256':sha(Y/'mapping-policy/membership-route-contract.json'),
 'owned_count':409,'owned_theorems':sum(r['kind']=='theorem' for r in owners.values()),'core_owned_count':len(core),'core_theorems':sum(r['kind']=='theorem' for r in core),
 'core_axiom_union':[],'all_owned_exclusion_count':len(owner_rows),'diagnostic_owned_count':sum(bool(r['historical_suppliers_reached']) for r in owner_rows),
 'route_count':len(route_rows),'ordinary_route_count':sum(not r['historical_suppliers_reached'] for r in route_rows),'diagnostic_route_count':sum(bool(r['historical_suppliers_reached']) for r in route_rows),
 'configured_historical_modules':10,'actually_imported_historical_modules':8,'historical_supplier_count':233,'auxiliary_direct_routes':auxiliary_direct_routes,'source_header_count':len(headers),'all_owned_routes':owner_rows,'routes':route_rows,
 'scope':'All409 actual-owned declarations freshly queried with builtin/memo agreement; six exact core modules192owners AX[]. Every owned imported TYPE/BODY closure is gated. Generic acceptance has no fixed target supplier; whole semantic frame proof uses no historical mathematical law. Exact scalar-section, reproductive-basis and original admission/history contexts remain explicit. Total complex inversion includes all points; no analytic extension at poles, full Specification, or foundation elimination is claimed.'}
for name,data in [('all-owned-route-gates.json',owner_gates),('route-specs.json',specs),('source-headers.json',headers),('routes.json',summary)]:
 (D/name).write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k not in ['routes','all_owned_routes']},indent=2));print('routes_sha256',sha(D/'routes.json'))
