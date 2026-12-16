"""Source-based membership route policy, before inspecting the full audit graph."""
from pathlib import Path
import hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');Y=R/'verification/work-native-kernel-return';D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());C='Concise.';G=C+'NativeEqualityProblemMembership.';K=C+'NativeKernelReturnMembership.';F=C+'NativeFrameKernelMembership.';P=C+'NativeGeometryPacket.'
pipeline=[C+'NativeEqualityCodecs.checkCode',C+'NativeEqualityCodecs.decodeProof',C+'NativeEqualityCodecs.decodeProblem',C+'NativeEqualityCore.infer',C+'NativeEqualitySemantics.check_sound',C+'NativeEqualityProblemSemantics.check_sound']
fixed=set()
for ns,names in [('NativeKernelReturnCore',['overlapProof','overlap_accepted','kernel_accepted','certificate']),('NativeKernelReturnProblemCore',['accepted']),('NativeFrameKernelCore',['overlapProof','overlap_accepted','accepted','certificate']),('NativeKernelReturnMembership',['code','code_accepted']),('NativeFrameKernelMembership',['code','code_accepted']),('NativeCompanionCore',['certificate','accepted']),('NativeCompanionMembership',['code','code_accepted'])]:fixed|={C+ns+'.'+n for n in names}
proxy=['Drk.Logicality.NativeArithmetic.NFormula','Concise.ConstructiveCodecs.encodeNFormula','Concise.ConstructiveCodecs.decodeNFormula']
routes={}
def add(root,direct,required=(),context=False,truth=True,own_fixed=()):
 required=set(required)|set(direct)
 if truth:required.update(pipeline)
 routes[root]={'group':'native-kernel-membership','required':sorted(required),'direct_body':sorted(direct),'forbidden':sorted(fixed-set(own_fixed)),'forbidden_prefixes':proxy,'diagnostic_expected_present':None,'diagnostic_kind':'pending-full-graph','fixed_certificate_independence':not bool(own_fixed),'source_context_class':'inherited-admission-or-history' if context else 'strict-entailment-or-stored-syntax','permitted_historical_supplier_boundary':'Exact measured subset of all monitored old theorem suppliers; must be presented as inherited context, never absence' if context else 'Only Drk.FPL.CarriedAnchorFrame.companion._proof_1 numeric helper may be present; every substantive old frame/kernel/return theorem must be absent','fixed_supplier_policy':'All fixed companion and both kernel/frame acceptance providers forbidden' if not own_fixed else 'Only this target construction certificate/code providers may be used; the other fixed target providers remain forbidden'}
add(G+'stored_packet_iff',[C+'NativeEqualityCodecs.decodeProblem_encode',C+'NativeEqualityProblemInterpretation.problem_packet_view','Drk.Logicality.NativeArithmetic.naturalSection_injective'],[C+'NativeEqualityCodecs.checkCode'],truth=False)
add(G+'accepted_sound',[C+'NativeEqualityCodecs.checkCode_problem',C+'NativeEqualityProblemSemantics.check_sound'])
add(G+'stored_of_accepted',[G+'stored_packet_iff',G+'accepted_sound'])
add(G+'member_iff',[P+'packet_admissible_iff','Drk.Logicality.Datum.admissible_iff_reproduces',G+'stored_of_accepted'],context=True)
add(G+'member_sound',[G+'accepted_sound'])
add(G+'member_native',[C+'NativeEqualityProblemInterpretation.problem_packet_view',G+'member_sound'])
add(G+'member_at',[G+'member_iff','Drk.Logicality.Datum.orbit_admissible'],context=True)
add(G+'member_history',[G+'member_iff',P+'packet_admissible_iff',G+'member_at',P+'orbit_packet','Drk.Logicality.Datum.orbit_event'],context=True)
add(G+'member_source_sections',[P+'packet_source_history'],context=True,truth=False)
add(G+'member_four_returns',[P+'packet_four_returns',G+'member_iff'],context=True)
add(G+'member_exists_of_source',[G+'member_iff'],context=True)
add(G+'member_exists',[G+'member_exists_of_source','Drk.Logicality.Datum.nonempty'],context=True)
for ns,core,meaning,accepted in [(K,'NativeKernelReturnCore','NativeKernelReturnProblemMeaning','NativeKernelReturnProblemCore.accepted'),(F,'NativeFrameKernelCore','NativeFrameKernelMeaning','NativeFrameKernelCore.accepted')]:
 allowed={n for n in fixed if n.startswith(C+core+'.') or n in {ns+'code',ns+'code_accepted',C+accepted}}
 add(ns+'code_accepted',[C+'NativeEqualityCodecs.checkCode_encoded',C+accepted],[C+'NativeEqualityCodecs.decodeProof',C+'NativeEqualityCodecs.decodeProblem',C+'NativeEqualityCore.infer'],truth=False,own_fixed=allowed)
 add(ns+'full_statement_of_member',[C+meaning+'.problem_iff_full',G+'member_sound'])
 add(ns+'native_statement_of_member',[G+'member_native'])
 add(ns+'solution_member_of_source',[G+'member_exists_of_source',ns+'code_accepted'],context=True,own_fixed=allowed)
 add(ns+'solution_member',[G+'member_exists',ns+'code_accepted'],context=True,own_fixed=allowed)
 add(ns+'solution_member_history',[ns+'solution_member',G+'member_history',ns+'full_statement_of_member'],context=True,own_fixed=allowed)
add(K+'whole_kernel_of_member',[K+'full_statement_of_member'])
add(F+'kernel_at_source',[F+'full_statement_of_member'],[C+'NativeFrameKernelMeaning.problem_iff_full'])
routes[F+'kernel_at_source']['forbidden']+=['Drk.Logicality.Datum.admissible_iff','Drk.Logicality.Datum.admissible_iff_reproduces','Drk.Logicality.Datum.admissible_iff_carriage']
add(F+'kernel_at_packet',[F+'kernel_at_source'])
add(F+'kernel_in_history',[P+'orbit_packet',F+'native_statement_of_member',F+'kernel_at_packet',G+'member_at'],context=True)
assert len(routes)==28
out={'status':'source-based-proposal-awaiting-full-graph','ready':False,'prototype_source_cohort_sha256':sha(Y/'prototype-source-cohort.json'),'source_review_sha256':sha(D/'three-membership-source-review.json'),'route_count':len(routes),'routes':routes,'fixed_suppliers':sorted(fixed),'scope':'Full TYPE/BODY/constructor closure must be validated on the one canonical prototype audit. Requirements are source-derived, not inferred from desired absence. Exact historical intersections and representative paths must be recorded before sealing. Any substantive old supplier in a strict entailment root is a failure, not automatically converted to a diagnostic. Inherited admission/history roots remain precise diagnostics and arbitrary-code roots still forbid fixed acceptance suppliers.','main_files_written':False}
p=D/'membership-route-proposal.json';assert not p.exists();p.write_text(json.dumps(out,indent=2)+'\n');print(sha(p))
