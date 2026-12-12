from pathlib import Path
from collections import Counter,deque
import hashlib,json
A=Path(__file__).resolve().parent;J=A.parent;M=J/'membership';read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=read(A/'result.json');assert r['status']=='passed' and r['exit_code']==0 and r['bound_sources_artifacts_unchanged'] and r['all_actual_import_artifacts_bound'];assert r['inputs_sha256']==sha(A/'inputs.json')
raw=read(A/'full-graph.json');g={v['name']:v for v in raw};assert len(g)==len(raw)==22271
edges={n:set(v['dependencies'])|set(v['type_references'])|set(v['body_references']) for n,v in g.items()};assert all(v<=g.keys() for v in edges.values());assert all(v['kind']!='missing' for v in g.values())
owned={v['name']:v for v in read(A/'owned-axioms.json')['rows']};assert len(owned)==50 and set(owned)==set(read(A/'compiled-inventory.json'))
mods=set(read(M/'arbitrary-source-cohort.json')['modules']);assert set(owned)=={n for n,v in g.items() if v['module'] in mods}
H={v['name'] for v in read(A/'imported-drk-theorem-inventory.json')};assert len(H)==2037
cache={}
def closure(n):
 if n not in cache:
  s=set();todo=[n]
  while todo:
   k=todo.pop()
   if k not in s:s.add(k);todo.extend(edges[k])
  cache[n]=s
 return cache[n]
def old_context(*anchors):return set().union(*(H&closure(n) for n in anchors))
# These are source-derived pre-existing scalar/packet/Datum suppliers, not
# permissions inferred from the new theorem's observed dependency closure.
anchors={
 'none':[],
 'scalar_representation':['Concise.NativeGeometryInterpretation.ScalarSection'],
 'scalar_readout':['Drk.Logicality.NativeArithmetic.readOrigin_scalarSection'],
 'numeric_headers':['Drk.Logicality.NativeArithmetic.naturalSection_injective'],
 'admission_reproduction':['Concise.NativeGeometryPacket.packet_admissible_iff','Drk.Logicality.Datum.admissible_iff_reproduces','Drk.Logicality.NativeArithmetic.naturalSection_injective','Drk.Logicality.NativeArithmetic.readOrigin_scalarSection'],
 'source_specification_type':['Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1'],
}
contexts={k:old_context(*ns) for k,ns in anchors.items()}
# The exact original source-state/basis type support is explicitly named.
contexts['source_state_type']={
 'Drk.DRK.ClosureProposal.kernel_ne_zero','Drk.FPL.CarriedAnchorFrame.companion._proof_1',
 'Drk.FPL.GlobalReturnSuccessor.sectionTransport._proof_1','Drk.FPL.IntrinsicPhaseSuccessor.gluedProposal._proof_1',
 'Drk.FPL.KernelSectionTransport.overlap_adjoint','Drk.FPL.KernelSectionTransport.pullback._proof_1',
 'Drk.FPL.KernelSectionTransport.pullback._proof_2','Drk.FPL.KernelSectionTransport.pullback_section',
 'Drk.FPL.ReproductiveSpecificationSymmetry.Specification._proof_1',
 'Drk.Logicality.NativeArithmetic.scalarSection._proof_1','Drk.Logicality.NativeEquations.originSection._proof_1',
 '_private.Drk.Papers.NoFreeParameters.GlobalReturnSuccessor.0.Drk.FPL.GlobalReturnSuccessor.canonical_nonzero',
 '_private.Drk.Papers.NoFreeParameters.GlobalReturnSuccessor.0.Drk.FPL.GlobalReturnSuccessor.pullback_mem'}
contexts['state_and_scalar_readout']=contexts['source_state_type']|contexts['scalar_readout']
contexts['orbit_admission']=contexts['admission_reproduction']|old_context('Drk.Logicality.Datum.orbit_admissible')
contexts['four_return']=contexts['admission_reproduction']|old_context('Concise.NativeGeometryPacket.packet_four_returns')
contexts['full_history']=contexts['orbit_admission']|old_context('Drk.Logicality.Datum.orbit_event','Concise.NativeGeometryPacket.orbit_packet')
contexts['source_sections']=old_context('Concise.NativeGeometryPacket.packet_source_history')|contexts['source_specification_type']
assert {k:len(v) for k,v in contexts.items()}=={'none':0,'scalar_representation':2,'scalar_readout':6,'numeric_headers':8,'admission_reproduction':59,'source_specification_type':1,'source_state_type':13,'state_and_scalar_readout':17,'orbit_admission':80,'four_return':92,'full_history':93,'source_sections':20}
I='Concise.NativeJointSectionInterpretation.';N='Concise.NativeJointMembership.';S='Concise.NativeJointSpecificationMembership.'
groups={}
for n in owned:
 if n.startswith(I):
  s=n[len(I):]
  if s in ['RuleCode','inferRule']:group='none'
  elif s in ['Scalar','ofComplex','readout','ops','NativeHolds','scalar_equality','all_scalar_sections','ofComplex._proof_1']:group='scalar_representation'
  elif s in ['readout_ofComplex','ofComplex_readout','readout_injective','interpretation','rules_sound'] or s.startswith('interpretation._proof_'):group='scalar_readout'
  else:raise AssertionError(n)
 elif n.startswith(N):
  group={'Member':'source_state_type','ReproductiveFormulaHolds':'source_state_type','StoredFormulaHolds':'scalar_representation','checkCode':'none','accepted_sound':'scalar_readout','stored_packet_iff':'numeric_headers','stored_of_accepted':'numeric_headers','member_native':'state_and_scalar_readout','member_iff':'admission_reproduction','member_exists_of_source':'admission_reproduction','member_at':'orbit_admission','member_four_returns':'four_return','member_history':'full_history','member_source_sections':'source_sections'}[n[len(N):]]
 elif n.startswith(S):
  group={'Member':'source_state_type','checkCode':'none','decoded_of_accepted':'none','formulaCode':'none','formulaCode.eq_1':'none','member_native':'state_and_scalar_readout','member_source':'source_state_type','native_of_accepted':'scalar_readout','native_full_of_accepted':'scalar_readout','source_of_accepted':'source_specification_type','member_iff':'admission_reproduction','member_exists_of_source':'admission_reproduction','member_at':'orbit_admission','member_four_returns':'four_return'}[n[len(S):]]
 else:raise AssertionError(n)
 groups[n]=group
# Fixed mathematical providers are excluded for every owned declaration, even
# contextual admission/history wrappers. Existing original Datum laws are
# separately named above and are not conflated with new certificate providers.
fixed_suffixes=('.accepted','.certificate','.code_accepted','.full','.complex_full','.source','.fields_unique','.relation_unique')
banned_prefixes=['Concise.NativeJointSpecificationCertificate.','Concise.NativeJointSpecificationCode.','Concise.NativeJointSpecificationMeaning.']
old_checker={'Concise.NativeJointExtensible.check','Concise.NativeJointExtensible.checkTyped'}
axes={n for n,v in g.items() if v['kind']=='axiom'};assert axes<={'propext','Quot.sound','Classical.choice'}
gates={}
for n,row in owned.items():
 c=closure(n);hits=H&c;expected=contexts[groups[n]]
 assert hits==expected,(n,sorted(hits-expected),sorted(expected-hits))
 assert set(row['builtin_axioms'])==set(row['memoized_axioms'])==axes&c and row['equal']
 assert not old_checker&c
 assert not any(k.startswith('Concise.') and (k.endswith(fixed_suffixes) or any(k.startswith(p) for p in banned_prefixes)) for k in c)
 gates[n]={'module':row['module'],'kind':row['kind'],'axioms':sorted(axes&c),'full_dependency_count':len(c),'context_group':groups[n],'historical_suppliers_expected_present':sorted(expected),'historical_suppliers_forbidden_absent':sorted(H-expected),'fixed_certificate_providers_absent':True,'old_proof_building_checker_absent':True}

def path(root,target,first):
 starts=g[root][first];todo=deque((k,[root,k]) for k in starts);seen=set()
 while todo:
  n,p=todo.popleft()
  if n==target:return p
  if n in seen:continue
  seen.add(n);todo.extend((k,p+[k]) for k in sorted(edges[n]) if k not in seen)
 return None
paths={n:{h:{'TYPE':path(n,h,'type_references'),'BODY':path(n,h,'body_references')} for h in sorted(contexts[groups[n]])} for n in owned}
for n,rows in paths.items():assert all(v['TYPE'] or v['BODY'] for v in rows.values()),n
spec={}
def add(n,req=(),direct=()):spec[n]={'required':list(req),'direct_body':list(direct)}
add(I+'Scalar',['Concise.NativeGeometryInterpretation.ScalarSection'])
add(I+'readout_injective',[I+'ofComplex_readout'])
add(I+'interpretation',[I+'readout_injective',I+'readout_ofComplex'])
add(I+'scalar_equality',[I+'Scalar'])
add(I+'all_scalar_sections',[I+'Scalar','Concise.NativeJointTypedMeaning.evalFormula'])
add(I+'rules_sound',['Concise.NativeJointScalarReflectionSemantics.ruleSound','Concise.NativeJointNormalizationInference.inferRule_sound','Concise.NativeJointComputationInference.inferRule_sound','Concise.NativeJointFiniteInference.inferRule_sound'])
add(N+'checkCode',['Concise.NativeJointExtendedCodecs.decodeProof','Concise.NativeJointCodecs.decodeFormula','Concise.NativeJointBooleanChecker.check'])
add(N+'stored_packet_iff',['Drk.Logicality.NativeArithmetic.naturalSection_injective','Concise.NativeJointCodecs.decodeFormula_encode'])
add(N+'accepted_sound',['Concise.NativeJointBooleanProofCodecs.rawCheck_decoded','Concise.NativeJointBooleanChecker.check_sound',I+'rules_sound'],['Concise.NativeJointBooleanProofCodecs.rawCheck_decoded','Concise.NativeJointBooleanChecker.check_sound',I+'rules_sound'])
add(N+'stored_of_accepted',[N+'accepted_sound',N+'stored_packet_iff'],[N+'accepted_sound',N+'stored_packet_iff'])
add(N+'member_iff',['Concise.NativeGeometryPacket.packet_admissible_iff','Drk.Logicality.Datum.admissible_iff_reproduces',N+'stored_of_accepted'])
add(N+'member_native',[N+'accepted_sound'],[N+'accepted_sound'])
add(N+'member_at',['Drk.Logicality.Datum.orbit_admissible',N+'member_iff'])
add(N+'member_history',['Concise.NativeGeometryPacket.orbit_packet','Concise.NativeGeometryPacket.formula_section','Concise.NativeGeometryPacket.proof_section','Concise.NativeGeometryPacket.valuation_section','Drk.Logicality.Datum.orbit_event',N+'member_at'])
add(N+'member_source_sections',['Concise.NativeGeometryPacket.packet_source_history'],['Concise.NativeGeometryPacket.packet_source_history'])
add(N+'member_four_returns',['Concise.NativeGeometryPacket.packet_four_returns'],['Concise.NativeGeometryPacket.packet_four_returns'])
add(N+'member_exists_of_source',[N+'member_iff'],[N+'member_iff'])
add(S+'formulaCode',['Concise.NativeJointCodecs.encodeFormula','Concise.NativeJointSentence.sentence'])
add(S+'decoded_of_accepted',['Concise.NativeJointBooleanProofCodecs.rawCheck_decoded','Concise.NativeJointCodecs.decodeFormula_encode'])
add(S+'native_of_accepted',[N+'accepted_sound'],[N+'accepted_sound'])
add(S+'source_of_accepted',[S+'decoded_of_accepted','Concise.NativeJointSpecificationSoundness.source_of_accepted'],[S+'decoded_of_accepted','Concise.NativeJointSpecificationSoundness.source_of_accepted'])
add(S+'native_full_of_accepted',[S+'decoded_of_accepted','Concise.NativeJointSpecificationSoundness.generic_of_accepted',I+'interpretation'],[S+'decoded_of_accepted','Concise.NativeJointSpecificationSoundness.generic_of_accepted',I+'interpretation'])
for s,required in [('member_iff',N+'member_iff'),('member_native',N+'member_native'),('member_source',S+'source_of_accepted'),('member_at',N+'member_at'),('member_four_returns',N+'member_four_returns'),('member_exists_of_source',N+'member_exists_of_source')]:add(S+s,[required],[required])
routes={}
for n,s in spec.items():
 assert set(s['required'])<=closure(n),(n,set(s['required'])-closure(n));assert set(s['direct_body'])<=set(g[n]['body_references']),(n,set(s['direct_body'])-set(g[n]['body_references']))
 routes[n]={**s,**gates[n]}
summary={'status':'passed','source_cohort_sha256':sha(M/'arbitrary-source-cohort.json'),'audit_result_sha256':sha(A/'result.json'),'modules':3,'owned_count':50,'owned_theorems':sum(r['kind']=='theorem' for r in owned.values()),'full_graph_nodes':22271,'all_owned_routes':50,'selected_routes':len(routes),'actual_imported_modules':5615,'monitored_imported_drk_theorems':2037,'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in owned.values())),'all_owners_fixed_certificate_independent':True,'pure_numeric_decoder_old_source_context_count':0,'native_accepted_sound_scalar_support_count':6,'source_accepted_sound_numeric_type_support_count':1,'contextual_owner_count':sum(bool(contexts[groups[n]]) for n in owned),'source_admission_retained':True,'fixed_joint_certificate_or_member_claimed':False,'scope':'Three actual scalar-section interpretation/arbitrary-code reproductive membership modules. All new fixed target certificate providers absent. Native truth retains six explicit scalar-section readout laws; source truth retains one numeric type helper. Original source admission/reproduction/history retains exact original Datum/frame/transport/specification context, including original target conclusions; this is recorded, not claimed eliminated. Complex scalars, Mathlib and Lean standard axioms remain semantic foundations.','main_written':False,'original_written':False}
for f,o in [('context-anchors.json',anchors),('context-sets.json',{k:sorted(v) for k,v in contexts.items()}),('context-paths.json',paths),('all-owned-route-gates.json',gates),('route-specs.json',spec),('routes.json',routes),('summary.json',summary)]:
 p=A/f;assert not p.exists();p.write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(summary,indent=2))
