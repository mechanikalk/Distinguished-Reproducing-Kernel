import Lean
import Concise.ProjectorCovarianceDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorCovarianceAudit
def direct (env : Environment) (name : Name) : Array Name :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]
def reachable (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    pending := pending ++ direct env name
  return seen



run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.ProjectorCovarianceDraft.trace_end_projector, #[`Concise.ProjectorCovarianceDraft.end_mul_rankOne, `Concise.GenericTraceProjectors.rankOne_trace, `LinearMap.trace_smulRight, `Concise.GenericTraceProjectors.projector], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.moment_trace, #[`Concise.ProjectorCovarianceDraft.moment, `Concise.ProjectorCovarianceDraft.trace_end_projector, `Concise.ProjectorCovarianceDraft.end_mul_rankOne, `Concise.GenericTraceProjectors.rankOne_trace], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.source_covariance, #[`Concise.ProjectorCovarianceDraft.projector_covariance, `Concise.ProjectorCovarianceDraft.centered_covariance, `Concise.ProjectorCovarianceDraft.moment_covariance, `Concise.ProjectorCovarianceDraft.moment_real, `Concise.ProjectorCovarianceDraft.moment_star, `Concise.ProjectorCovarianceDraft.skew_conjugate, `Concise.ProjectorCovarianceDraft.nonnull_transport, `Concise.ProjectorCovarianceDraft.pairing_pullback, `Concise.GenericTraceProjectors.projector_action, `LinearEquiv.conj], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.rayProjector_covariance, #[`Concise.ProjectorCovarianceDraft.rayProjector, `Concise.ProjectorCovarianceDraft.rayAction, `Projectivization.lift, `Projectivization.map, `Concise.ProjectorCovarianceDraft.projector_covariance], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.rayMoment_covariance, #[`Concise.ProjectorCovarianceDraft.rayMoment, `Concise.ProjectorCovarianceDraft.rayMoment_mk, `Concise.ProjectorCovarianceDraft.moment_trace, `Concise.ProjectorCovarianceDraft.moment_covariance, `Projectivization.map], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.projective_source_covariance, #[`Concise.ProjectorCovarianceDraft.ray_nonnull_transport, `Concise.ProjectorCovarianceDraft.skew_conjugate, `Concise.ProjectorCovarianceDraft.rayMoment_real, `Concise.ProjectorCovarianceDraft.rayProjector_covariance, `Concise.ProjectorCovarianceDraft.rayCentered_covariance, `Concise.ProjectorCovarianceDraft.rayMoment_covariance, `Concise.ProjectorCovarianceDraft.RayNonNull, `Concise.ProjectorCovarianceDraft.rayNonNull_mk_iff, `Projectivization.lift, `Projectivization.map], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.rayAction_lift_independent, #[`Concise.ProjectorCovarianceDraft.scaledLift, `Concise.ProjectorCovarianceDraft.rayAction, `Projectivization.mk_eq_mk_iff, `Projectivization.map, `LinearEquiv.smulOfUnit], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.conjugation_lift_independent, #[`Concise.ProjectorCovarianceDraft.scaledLift, `LinearEquiv.smulOfUnit, `LinearEquiv.conj], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.coadjoint_lift_independent, #[`Concise.ProjectorCovarianceDraft.scaledLift, `LinearEquiv.smulOfUnit, `LinearEquiv.conj], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.unitary_lift_phase, #[`Concise.ProjectorCovarianceDraft.scaledLift, `Concise.ProjectorCovarianceDraft.pairing_smul, `Concise.ProjectorCovarianceDraft.Preserves], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.rayMoment_form_scale, #[`Concise.ProjectorCovarianceDraft.rayProjector_form_scale, `Concise.GenericTraceProjectors.projector_form_scale], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.rayNonNull_form_scale_iff, #[`Concise.ProjectorCovarianceDraft.rayNonNull_mk_iff, `Concise.ProjectorCovarianceDraft.nonnull_scale_iff], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovarianceDraft.matrixMoment_ratio, #[`Concise.ProjectorCovarianceDraft.matrixMoment_eq_moment, `Concise.ProjectorCovarianceDraft.trace_end_projector, `Concise.GenericTraceProjectors.signed_matrix_projector, `Matrix.trace_toLin'_eq, `Concise.GenericTraceProjectors.signedForm_apply], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCovarianceDraft.signed_source_covariance, #[`Concise.ProjectorCovarianceDraft.matrix_projector_covariance, `Concise.ProjectorCovarianceDraft.matrix_centered_covariance, `Concise.ProjectorCovarianceDraft.matrix_moment_covariance, `Concise.ProjectorCovarianceDraft.projector_covariance, `Concise.ProjectorCovarianceDraft.centered_covariance, `Concise.ProjectorCovarianceDraft.moment_covariance, `Concise.ProjectorCovarianceDraft.moment_real, `Concise.GenericTraceProjectors.signed_matrix_projector, `Concise.GenericTraceProjectors.signed_matrix_centered, `Matrix.toLin'], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCovarianceDraft.actual_event_covariance, #[`Concise.ProjectorCovarianceDraft.projective_source_covariance, `Concise.ProjectorCovarianceDraft.event_preserves, `Concise.LogicTransport.eventEquiv, `Concise.LogicTransport.eventLinear, `Concise.CarriedTransport.event_pairing, `Drk.FPL.GlobalReturnSuccessor.sharedReturn, `Drk.FPL.GlobalReturnSuccessor.sharedReturn_unitary], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted])]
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
#check Concise.ProjectorCovarianceDraft.SkewAdjoint
#check Concise.ProjectorCovarianceDraft.Preserves
#check Concise.ProjectorCovarianceDraft.moment
#check Concise.ProjectorCovarianceDraft.nonnull_transport
#check Concise.ProjectorCovarianceDraft.pairing_pullback
#check Concise.ProjectorCovarianceDraft.projector_covariance
#check Concise.ProjectorCovarianceDraft.conj_one
#check Concise.ProjectorCovarianceDraft.centered_covariance
#check Concise.ProjectorCovarianceDraft.skew_conjugate
#check Concise.ProjectorCovarianceDraft.moment_covariance
#check Concise.ProjectorCovarianceDraft.moment_star
#check Concise.ProjectorCovarianceDraft.moment_real
#check Concise.ProjectorCovarianceDraft.moment_form_scale
#check Concise.ProjectorCovarianceDraft.centered_form_scale
#check Concise.ProjectorCovarianceDraft.projector_coadjoint_covariance
#check Concise.ProjectorCovarianceDraft.source_covariance
#check Concise.ProjectorCovarianceDraft.end_mul_rankOne
#check Concise.ProjectorCovarianceDraft.trace_end_projector
#check Concise.ProjectorCovarianceDraft.moment_trace
#check Concise.ProjectorCovarianceDraft.pairing_smul
#check Concise.ProjectorCovarianceDraft.nonnull_scale_iff
#check Concise.ProjectorCovarianceDraft.projector_scale_total
#check Concise.ProjectorCovarianceDraft.rayProjector
#check Concise.ProjectorCovarianceDraft.rayProjector_mk
#check Concise.ProjectorCovarianceDraft.RayNonNull
#check Concise.ProjectorCovarianceDraft.rayNonNull_mk_iff
#check Concise.ProjectorCovarianceDraft.rayAction
#check Concise.ProjectorCovarianceDraft.rayAction_mk
#check Concise.ProjectorCovarianceDraft.ray_nonnull_transport
#check Concise.ProjectorCovarianceDraft.rayCentered
#check Concise.ProjectorCovarianceDraft.rayCentered_mk
#check Concise.ProjectorCovarianceDraft.rayProjector_covariance
#check Concise.ProjectorCovarianceDraft.rayCentered_covariance
#check Concise.ProjectorCovarianceDraft.rayProjector_form_scale
#check Concise.ProjectorCovarianceDraft.scaledLift
#check Concise.ProjectorCovarianceDraft.scaledLift_apply
#check Concise.ProjectorCovarianceDraft.scaledLift_symm_apply
#check Concise.ProjectorCovarianceDraft.rayAction_lift_independent
#check Concise.ProjectorCovarianceDraft.conjugation_lift_independent
#check Concise.ProjectorCovarianceDraft.coadjoint_lift_independent
#check Concise.ProjectorCovarianceDraft.unitary_lift_phase
#check Concise.ProjectorCovarianceDraft.rayMoment
#check Concise.ProjectorCovarianceDraft.rayMoment_mk
#check Concise.ProjectorCovarianceDraft.moment_of_same_ray
#check Concise.ProjectorCovarianceDraft.rayMoment_covariance
#check Concise.ProjectorCovarianceDraft.rayMoment_real
#check Concise.ProjectorCovarianceDraft.rayMoment_form_scale
#check Concise.ProjectorCovarianceDraft.projective_source_covariance
#check Concise.ProjectorCovarianceDraft.rayNonNull_form_scale_iff
#check Concise.ProjectorCovarianceDraft.skew_form_scale_iff
#check Concise.ProjectorCovarianceDraft.matrixMoment
#check Concise.ProjectorCovarianceDraft.matrixMoment_eq_moment
#check Concise.ProjectorCovarianceDraft.matrixMoment_ratio
#check Concise.ProjectorCovarianceDraft.signed_preserves
#check Concise.ProjectorCovarianceDraft.matrix_projector_covariance
#check Concise.ProjectorCovarianceDraft.matrix_centered_covariance
#check Concise.ProjectorCovarianceDraft.matrix_moment_covariance
#check Concise.ProjectorCovarianceDraft.signed_source_covariance
#check Concise.ProjectorCovarianceDraft.event_preserves
#check Concise.ProjectorCovarianceDraft.actual_event_covariance
