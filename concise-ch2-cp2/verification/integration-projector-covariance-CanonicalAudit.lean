import Lean
import Concise.ProjectorCovariance
set_option maxHeartbeats 0
open Lean Elab Command
namespace CanonicalCovarianceAudit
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
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.ProjectorCovariance.trace_end_projector, #[`Concise.ProjectorCovariance.end_mul_rankOne, `Concise.GenericTraceProjectors.rankOne_trace, `LinearMap.trace_smulRight, `Concise.GenericTraceProjectors.projector], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.moment_trace, #[`Concise.ProjectorCovariance.moment, `Concise.ProjectorCovariance.trace_end_projector, `Concise.ProjectorCovariance.end_mul_rankOne, `Concise.GenericTraceProjectors.rankOne_trace], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.source_covariance, #[`Concise.ProjectorCovariance.projector_covariance, `Concise.ProjectorCovariance.centered_covariance, `Concise.ProjectorCovariance.moment_covariance, `Concise.ProjectorCovariance.moment_real, `Concise.ProjectorCovariance.moment_star, `Concise.ProjectorCovariance.skew_conjugate, `Concise.ProjectorCovariance.nonnull_transport, `Concise.ProjectorCovariance.pairing_pullback, `Concise.GenericTraceProjectors.projector_action, `LinearEquiv.conj], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.rayProjector_covariance, #[`Concise.ProjectorCovariance.rayProjector, `Concise.ProjectorCovariance.rayAction, `Projectivization.lift, `Projectivization.map, `Concise.ProjectorCovariance.projector_covariance], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.rayMoment_covariance, #[`Concise.ProjectorCovariance.rayMoment, `Concise.ProjectorCovariance.rayMoment_mk, `Concise.ProjectorCovariance.moment_trace, `Concise.ProjectorCovariance.moment_covariance, `Projectivization.map], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.projective_source_covariance, #[`Concise.ProjectorCovariance.ray_nonnull_transport, `Concise.ProjectorCovariance.skew_conjugate, `Concise.ProjectorCovariance.rayMoment_real, `Concise.ProjectorCovariance.rayProjector_covariance, `Concise.ProjectorCovariance.rayCentered_covariance, `Concise.ProjectorCovariance.rayMoment_covariance, `Concise.ProjectorCovariance.RayNonNull, `Concise.ProjectorCovariance.rayNonNull_mk_iff, `Projectivization.lift, `Projectivization.map], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.rayAction_lift_independent, #[`Concise.ProjectorCovariance.scaledLift, `Concise.ProjectorCovariance.rayAction, `Projectivization.mk_eq_mk_iff, `Projectivization.map, `LinearEquiv.smulOfUnit], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.conjugation_lift_independent, #[`Concise.ProjectorCovariance.scaledLift, `LinearEquiv.smulOfUnit, `LinearEquiv.conj], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.coadjoint_lift_independent, #[`Concise.ProjectorCovariance.scaledLift, `LinearEquiv.smulOfUnit, `LinearEquiv.conj], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.unitary_lift_phase, #[`Concise.ProjectorCovariance.scaledLift, `Concise.ProjectorCovariance.pairing_smul, `Concise.ProjectorCovariance.Preserves], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.rayMoment_form_scale, #[`Concise.ProjectorCovariance.rayProjector_form_scale, `Concise.GenericTraceProjectors.projector_form_scale], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.rayNonNull_form_scale_iff, #[`Concise.ProjectorCovariance.rayNonNull_mk_iff, `Concise.ProjectorCovariance.nonnull_scale_iff], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree]),
(`Concise.ProjectorCovariance.matrixMoment_ratio, #[`Concise.ProjectorCovariance.matrixMoment_eq_moment, `Concise.ProjectorCovariance.trace_end_projector, `Concise.GenericTraceProjectors.signed_matrix_projector, `Matrix.trace_toLin'_eq, `Concise.GenericTraceProjectors.signedForm_apply], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCovariance.signed_source_covariance, #[`Concise.ProjectorCovariance.matrix_projector_covariance, `Concise.ProjectorCovariance.matrix_centered_covariance, `Concise.ProjectorCovariance.matrix_moment_covariance, `Concise.ProjectorCovariance.projector_covariance, `Concise.ProjectorCovariance.centered_covariance, `Concise.ProjectorCovariance.moment_covariance, `Concise.ProjectorCovariance.moment_real, `Concise.GenericTraceProjectors.signed_matrix_projector, `Concise.GenericTraceProjectors.signed_matrix_centered, `Matrix.toLin'], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCovariance.actual_event_covariance, #[`Concise.ProjectorCovariance.projective_source_covariance, `Concise.ProjectorCovariance.event_preserves, `Concise.LogicTransport.eventEquiv, `Concise.LogicTransport.eventLinear, `Concise.CarriedTransport.event_pairing, `Drk.FPL.GlobalReturnSuccessor.sharedReturn, `Drk.FPL.GlobalReturnSuccessor.sharedReturn_unitary], #[`sorryAx, `Concise.SolutionMembership.ProofMember, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateSemantics.code_accepted])]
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
  IO.FS.writeFile "/private/tmp/CH2ProjectorCovariance/canonical-routes.json" (Json.arr rows).pretty
  logInfo m!"Checked {rows.size} routes"
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless owner == `Concise.ProjectorCovariance do continue
    let axioms ← collectAxioms name
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {name}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCovariance/canonical-owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end CanonicalCovarianceAudit
#check Concise.ProjectorCovariance.SkewAdjoint
#check Concise.ProjectorCovariance.Preserves
#check Concise.ProjectorCovariance.moment
#check Concise.ProjectorCovariance.nonnull_transport
#check Concise.ProjectorCovariance.pairing_pullback
#check Concise.ProjectorCovariance.projector_covariance
#check Concise.ProjectorCovariance.conj_one
#check Concise.ProjectorCovariance.centered_covariance
#check Concise.ProjectorCovariance.skew_conjugate
#check Concise.ProjectorCovariance.moment_covariance
#check Concise.ProjectorCovariance.moment_star
#check Concise.ProjectorCovariance.moment_real
#check Concise.ProjectorCovariance.moment_form_scale
#check Concise.ProjectorCovariance.centered_form_scale
#check Concise.ProjectorCovariance.projector_coadjoint_covariance
#check Concise.ProjectorCovariance.source_covariance
#check Concise.ProjectorCovariance.end_mul_rankOne
#check Concise.ProjectorCovariance.trace_end_projector
#check Concise.ProjectorCovariance.moment_trace
#check Concise.ProjectorCovariance.pairing_smul
#check Concise.ProjectorCovariance.nonnull_scale_iff
#check Concise.ProjectorCovariance.projector_scale_total
#check Concise.ProjectorCovariance.rayProjector
#check Concise.ProjectorCovariance.rayProjector_mk
#check Concise.ProjectorCovariance.RayNonNull
#check Concise.ProjectorCovariance.rayNonNull_mk_iff
#check Concise.ProjectorCovariance.rayAction
#check Concise.ProjectorCovariance.rayAction_mk
#check Concise.ProjectorCovariance.ray_nonnull_transport
#check Concise.ProjectorCovariance.rayCentered
#check Concise.ProjectorCovariance.rayCentered_mk
#check Concise.ProjectorCovariance.rayProjector_covariance
#check Concise.ProjectorCovariance.rayCentered_covariance
#check Concise.ProjectorCovariance.rayProjector_form_scale
#check Concise.ProjectorCovariance.scaledLift
#check Concise.ProjectorCovariance.scaledLift_apply
#check Concise.ProjectorCovariance.scaledLift_symm_apply
#check Concise.ProjectorCovariance.rayAction_lift_independent
#check Concise.ProjectorCovariance.conjugation_lift_independent
#check Concise.ProjectorCovariance.coadjoint_lift_independent
#check Concise.ProjectorCovariance.unitary_lift_phase
#check Concise.ProjectorCovariance.rayMoment
#check Concise.ProjectorCovariance.rayMoment_mk
#check Concise.ProjectorCovariance.moment_of_same_ray
#check Concise.ProjectorCovariance.rayMoment_covariance
#check Concise.ProjectorCovariance.rayMoment_real
#check Concise.ProjectorCovariance.rayMoment_form_scale
#check Concise.ProjectorCovariance.projective_source_covariance
#check Concise.ProjectorCovariance.rayNonNull_form_scale_iff
#check Concise.ProjectorCovariance.skew_form_scale_iff
#check Concise.ProjectorCovariance.matrixMoment
#check Concise.ProjectorCovariance.matrixMoment_eq_moment
#check Concise.ProjectorCovariance.matrixMoment_ratio
#check Concise.ProjectorCovariance.signed_preserves
#check Concise.ProjectorCovariance.matrix_projector_covariance
#check Concise.ProjectorCovariance.matrix_centered_covariance
#check Concise.ProjectorCovariance.matrix_moment_covariance
#check Concise.ProjectorCovariance.signed_source_covariance
#check Concise.ProjectorCovariance.event_preserves
#check Concise.ProjectorCovariance.actual_event_covariance
