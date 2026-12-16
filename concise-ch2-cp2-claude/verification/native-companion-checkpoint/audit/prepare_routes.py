from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
graph={r['name']:r for r in json.loads((D/'full-graph.json').read_text())}
owned=json.loads((D/'owned-axioms.json').read_text())['rows']
old=set(json.loads((D/'old-frame-theorems.json').read_text()))
helper='Drk.FPL.CarriedAnchorFrame.companion._proof_1'
old13=old-{ 'Drk.FPL.CarriedAnchorFrame.companion.eq_1','Drk.FPL.CarriedAnchorFrame.frame.eq_1','_private.Drk.Papers.NoFreeParameters.CarriedAnchorFrame.0.Drk.FPL.CarriedAnchorFrame.quarter.eq_1'}
def names(module, words):return {'Concise.'+module+'.'+w for w in words.split()}
context=names('NativeUniquePairMembership','member_iff member_at member_history member_four_returns member_exists_of_source member_exists') | names('NativeCompanionMembership','solution_member_of_source solution_member companion_in_history solution_member_history')
index=names('NativeUniquePairMembership','Member ReproductiveProblemHolds member_sound member_native member_source_sections') | names('NativeCompanionMembership','full_statement_of_member native_statement_of_member companion_at_source companion_at_packet')
fixed=names('NativeCompanionCore','certificate accepted') | names('NativeCompanionMembership','code code_accepted')
fixed_allowed=names('NativeCompanionMembership','code code_accepted solution_member_of_source solution_member solution_member_history')
owner_contract={r['name']:{'module':r['module'],'kind':r['kind'],'axioms':sorted(r['builtin_axioms'])} for r in owned}
all_owner_gates={}
for r in owned:
 root=r['name'];expected=old13 if root in context else {helper} if root in index else set()
 f=[] if r['module']=='NativeCompanionCore' or root in fixed_allowed else sorted(fixed)
 all_owner_gates[root]={'forbidden':sorted(old|set(f)|{'sorryAx'}),'diagnostic_expected_present':sorted(expected),'forbidden_prefixes':['Drk.Logicality.NativeArithmetic.NFormula','Concise.ConstructiveCodecs.decodeNFormula','Concise.ConstructiveCodecs.encodeNFormula'],'fixed_certificate_independence':bool(f)}
# Direct proof obligations below were chosen from the mathematical source, not inferred
# by deleting failing exclusions. All16 old-frame suppliers remain explicitly monitored.
M='Concise.NativeCompanionMeaning.';I='Concise.NativeUniquePairInterpretation.';U='Concise.NativeUniquePairMembership.';C='Concise.NativeCompanionMembership.'
S='Concise.NativeUniquePairSemantics.';K='Concise.NativeUniquePairCodecs.';P='Concise.NativeGeometryPacket.'
specs={}
def add(root,direct=(),required=(),exists=False):
 row={'group':'native-companion','required':sorted(set(direct)|set(required)),'direct_body':sorted(direct),'forbidden':all_owner_gates[root]['forbidden'],'forbidden_prefixes':all_owner_gates[root]['forbidden_prefixes'],'external_required':['ExistsUnique'] if exists else []}
 expected=all_owner_gates[root]['diagnostic_expected_present']
 if expected:row.update(diagnostic_only=True,diagnostic_expected_present=expected,diagnostic_kind='inherited-numeric-index-helper' if expected==[helper] else 'inherited-datum-existence-history')
 else:row.update(diagnostic_only=False,diagnostic_expected_present=[])
 specs[root]=row
add(M+'matrix_iff',[S+'evalMatrix','Concise.NativeGeometrySemantics.evalTerm'],exists=True)
add(M+'eval_problem_iff',[M+'eval_problem_iff._simp_1_1'],[M+'matrix_iff'],exists=True)
add(M+'holds_iff_coordinates',[M+'eval_problem_iff'],exists=True)
add(M+'coordinate_unit_iff')
add(M+'coordinates_iff_full',[M+'coordinate_unit_iff'],exists=True)
add(M+'problem_iff_full',[M+'holds_iff_coordinates',M+'coordinates_iff_full'],exists=True)
add(M+'full_of_accepted',[M+'problem_iff_full',S+'check_sound'],exists=True)
add(I+'readPair_scalarPair')
add(I+'scalarPair_readPair')
add(I+'scalarPair_injective',[I+'readPair_scalarPair'])
add(I+'equations_meaning',['Concise.NativeGeometryInterpretation.term_meaning'])
add(I+'guards_meaning',['Concise.NativeGeometryInterpretation.term_meaning'])
add(I+'scalarValues_writePair',[I+'scalarPair_readPair','Concise.NativeGeometryInterpretation.scalarValues_write'])
add(I+'equations_writePair',[I+'equations_meaning',I+'scalarValues_writePair'])
add(I+'uniquePair_iff',[I+'scalarPair_readPair',I+'readPair_scalarPair'],exists=True)
add(I+'matrix_meaning',[I+'uniquePair_iff',I+'guards_meaning',I+'equations_meaning',I+'equations_writePair'],exists=True)
add(I+'parameters_meaning',['Concise.NativeGeometryInterpretation.scalarValues_write'])
add(I+'problem_meaning',[I+'parameters_meaning',I+'matrix_meaning'],exists=True)
add(I+'problem_packet_view',[I+'problem_meaning',P+'valuationView_packet','Concise.NativeGeometryInterpretation.scalarValues_prepare'],exists=True)
add(U+'stored_packet_iff',[I+'problem_packet_view',K+'decodeProblem_encode'],exists=True)
add(U+'accepted_sound',[K+'checkCode_problem',S+'check_sound'],exists=True)
add(U+'stored_of_accepted',[U+'stored_packet_iff',U+'accepted_sound'],exists=True)
add(U+'member_iff',[U+'stored_of_accepted',P+'packet_admissible_iff'],exists=True)
add(U+'member_sound',[U+'accepted_sound'],exists=True)
add(U+'member_native',[I+'problem_packet_view',U+'member_sound'],exists=True)
add(U+'member_at',[U+'member_iff'],exists=True)
add(U+'member_history',[U+'member_at',U+'member_iff',P+'orbit_packet'],exists=True)
add(U+'member_source_sections',[P+'packet_source_history'],exists=True)
add(U+'member_four_returns',[P+'packet_four_returns',U+'member_iff'],exists=True)
add(U+'member_exists_of_source',[U+'member_iff'],exists=True)
add(U+'member_exists',[U+'member_exists_of_source'],exists=True)
add(C+'code_accepted',[K+'checkCode_encoded','Concise.NativeCompanionCore.accepted'])
add(C+'full_statement_of_member',[M+'problem_iff_full',U+'member_sound'],exists=True)
add(C+'native_statement_of_member',[U+'member_native'],exists=True)
add(C+'solution_member_of_source',[U+'member_exists_of_source',C+'code_accepted'],exists=True)
add(C+'solution_member',[U+'member_exists',C+'code_accepted'],exists=True)
add(C+'companion_at_source',[C+'full_statement_of_member'],exists=True)
add(C+'companion_at_packet',[C+'companion_at_source'],exists=True)
add(C+'companion_in_history',[P+'orbit_packet',C+'native_statement_of_member',C+'companion_at_packet',U+'member_at'],exists=True)
add(C+'solution_member_history',[C+'solution_member',C+'companion_in_history',C+'full_statement_of_member',U+'member_history'],exists=True)
for word in 'accepted wrongSign_rejected wrongMultiplier_rejected missingUnit_rejected capturedPremise_rejected aliasedIndices_rejected'.split():
 add('Concise.NativeCompanionCore.'+word,required=['Concise.NativeUniquePairCore.check'])
assert set(context)|set(index) <= set(owner_contract)
for filename,obj in [('owned-contract.json',owner_contract),('all-owned-route-gates.json',all_owner_gates),('route-specs.json',specs)]:
 (D/filename).write_text(json.dumps(obj,indent=2)+'\n')
print('Prepared',len(owner_contract),'owner gates and',len(specs),'selected routes')
