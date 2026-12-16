from pathlib import Path
import json,re
p=Path('/private/tmp/CH2ProjectorCovariance');base=Path('/private/tmp/CH2ProjectorCertificateIntegration/Audit.lean').read_text();helper=base[base.index('def direct'):base.index('run_cmd do')]
N='Concise.ProjectorCovarianceDraft.'
common=['sorryAx','Concise.SolutionMembership.ProofMember','Concise.ProjectorCertificateCore.accepted','Concise.ProjectorCertificateSemantics.code_accepted']
generic=common+['Concise.TraceProjectors.projector','Concise.HermitianCycles.signedHermitian','Concise.ArbitraryHermitianGeometry.gram','Concise.ArbitraryHermitianGeometry.basisThree']
configs={}
def route(n,req,forbidden=generic):configs[N+n]={'required':[N+x[1:] if x.startswith('@') else x for x in req],'forbidden':forbidden}
route('trace_end_projector',['@end_mul_rankOne','Concise.GenericTraceProjectors.rankOne_trace','LinearMap.trace_smulRight','Concise.GenericTraceProjectors.projector'])
route('moment_trace',['@moment','@trace_end_projector','@end_mul_rankOne','Concise.GenericTraceProjectors.rankOne_trace'])
route('source_covariance',['@projector_covariance','@centered_covariance','@moment_covariance','@moment_real','@moment_star','@skew_conjugate','@nonnull_transport','@pairing_pullback','Concise.GenericTraceProjectors.projector_action','LinearEquiv.conj'])
route('rayProjector_covariance',['@rayProjector','@rayAction','Projectivization.lift','Projectivization.map','@projector_covariance'])
route('rayMoment_covariance',['@rayMoment','@rayMoment_mk','@moment_trace','@moment_covariance','Projectivization.map'])
route('projective_source_covariance',['@ray_nonnull_transport','@skew_conjugate','@rayMoment_real','@rayProjector_covariance','@rayCentered_covariance','@rayMoment_covariance','@RayNonNull','@rayNonNull_mk_iff','Projectivization.lift','Projectivization.map'])
route('rayAction_lift_independent',['@scaledLift','@rayAction','Projectivization.mk_eq_mk_iff','Projectivization.map','LinearEquiv.smulOfUnit'])
route('conjugation_lift_independent',['@scaledLift','LinearEquiv.smulOfUnit','LinearEquiv.conj'])
route('coadjoint_lift_independent',['@scaledLift','LinearEquiv.smulOfUnit','LinearEquiv.conj'])
route('unitary_lift_phase',['@scaledLift','@pairing_smul','@Preserves'])
route('rayMoment_form_scale',['@rayProjector_form_scale','Concise.GenericTraceProjectors.projector_form_scale'])
route('rayNonNull_form_scale_iff',['@rayNonNull_mk_iff','@nonnull_scale_iff'])
route('matrixMoment_ratio',['@matrixMoment_eq_moment','@trace_end_projector','Concise.GenericTraceProjectors.signed_matrix_projector','Matrix.trace_toLin\'_eq','Concise.GenericTraceProjectors.signedForm_apply'],common)
route('signed_source_covariance',['@matrix_projector_covariance','@matrix_centered_covariance','@matrix_moment_covariance','@projector_covariance','@centered_covariance','@moment_covariance','@moment_real','Concise.GenericTraceProjectors.signed_matrix_projector','Concise.GenericTraceProjectors.signed_matrix_centered','Matrix.toLin\''],common)
route('actual_event_covariance',['@projective_source_covariance','@event_preserves','Concise.LogicTransport.eventEquiv','Concise.LogicTransport.eventLinear','Concise.CarriedTransport.event_pairing','Drk.FPL.GlobalReturnSuccessor.sharedReturn','Drk.FPL.GlobalReturnSuccessor.sharedReturn_unitary'],common)
(p/'route-config.json').write_text(json.dumps(configs,indent=2)+'\n')
arr=lambda xs:'#['+', '.join('`'+x for x in xs)+']'
entries=',\n'.join('(`'+n+', '+arr(v['required'])+', '+arr(v['forbidden'])+')' for n,v in configs.items())
body='''import Lean
import Concise.ProjectorCovarianceDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorCovarianceAudit
'''+helper+'''
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name × Array Name) := #[ENTRIES]
  let mut rows : Array Json := #[]
  for (root, required, forbidden) in checks do
    unless (env.checked.get.find? root).isSome do throwError "Missing root {root}"
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in forbidden do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),
      ("closure_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCovariance/routes.json" (Json.arr rows).pretty
  logInfo m!"Checked {rows.size} routes"
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless owner == `Concise.ProjectorCovarianceDraft do continue
    let axioms ← collectAxioms name
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {name}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCovariance/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end ProjectorCovarianceAudit
'''.replace('ENTRIES',entries)
s=(p/'Concise/ProjectorCovarianceDraft.lean').read_text();names=re.findall(r'^(?:def|abbrev|theorem)\s+(\w+)',s,re.M)
body+='\n'.join('#check '+N+x for x in names)+'\n';(p/'Audit.lean').write_text(body)
headers=[]
for m in re.finditer(r'^(def|abbrev|theorem)\s+(\w+)',s,re.M):
 headers.append({'declaration':N+m[2],'kind':m[1],'line':s[:m.start()].count('\n')+1,'source_header':s[m.start():s.index(':=',m.start())].strip()})
(p/'source-signatures.json').write_text(json.dumps(headers,indent=2)+'\n');print('routes',len(configs),'signatures',len(names))
