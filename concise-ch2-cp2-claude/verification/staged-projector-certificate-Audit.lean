import Lean
import Concise.ProjectorCertificateSolutionDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorCertificateAudit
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
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.ProjectorCertificateCoreDraft.accepted, #[`Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProductCertificateCore.certificateFor_infers_of_checked, `Concise.CubicCheckerCore.check_of_infer], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx]),
(`Concise.ProjectorCertificateSemanticsDraft.formula_of_accepted, #[`Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Concise.CubicCheckerBridge.sentence_meaning], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSemanticsDraft.factor_of_formula, #[`Concise.ProjectiveInterpretation.complex_product_of_formula, `Concise.ProductCertificateCore.product_of_formula, `Concise.ProductCertificateCore.permutation_of_formula], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSemanticsDraft.outer_product_of_accepted, #[`Concise.ProjectorCertificateSemanticsDraft.formula_of_accepted, `Concise.ProjectorCertificateSemanticsDraft.factor_of_formula, `Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors, `Matrix.vecMulVec, `dotProduct, `Finset.sum_congr, `Finset.sum_mul], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSemanticsDraft.rankOne_of_accepted, #[`Concise.ProjectorCertificateSemanticsDraft.formula_of_accepted, `Concise.ProjectorCertificateSemanticsDraft.factor_of_formula, `Concise.ProjectorCertificateSemanticsDraft.rankOne_from_factors, `Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors, `Concise.TraceProjectors.dualRow_dot], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSemanticsDraft.projector_idempotent_of_accepted, #[`Concise.ProjectorCertificateSemanticsDraft.formula_of_accepted, `Concise.ProjectorCertificateSemanticsDraft.factor_of_formula, `Concise.ProjectorCertificateSemanticsDraft.projector_idempotent_from_factors, `Concise.ProjectorCertificateSemanticsDraft.projector_product_from_factors, `Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSolutionDraft.factor_of_member, #[`Concise.ProjectorCertificateSolutionDraft.packet_products, `Concise.CarriedCertificate.product_of_member, `Concise.CarriedInterpretation.interpretation, `Concise.CarriedInterpretation.readout_evaluate, `Concise.ProductSolution.product_of_accepted], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSolutionDraft.outer_product_of_member, #[`Concise.ProjectorCertificateSolutionDraft.factor_of_member, `Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors, `Matrix.vecMulVec, `dotProduct, `Finset.sum_congr, `Finset.sum_mul], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSolutionDraft.rankOne_of_member, #[`Concise.ProjectorCertificateSolutionDraft.factor_of_member, `Concise.ProjectorCertificateSemanticsDraft.rankOne_from_factors, `Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors, `Concise.TraceProjectors.dualRow_dot], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSolutionDraft.projector_idempotent_of_member, #[`Concise.ProjectorCertificateSolutionDraft.factor_of_member, `Concise.ProjectorCertificateSemanticsDraft.projector_idempotent_from_factors, `Concise.ProjectorCertificateSemanticsDraft.projector_product_from_factors, `Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSolutionDraft.stored_rankOne, #[`Concise.ProjectorCertificateSolutionDraft.rankOne_of_member, `Concise.ProjectorCertificateSolutionDraft.storedVector, `Concise.StoredFactorTransport.packetValues], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSolutionDraft.algebra_in_history, #[`Concise.ProjectorCertificateSolutionDraft.stored_rankOne, `Concise.ProjectorCertificateSolutionDraft.storedVector_nat, `Concise.ProjectorCertificateSolutionDraft.stored_section, `Concise.ProjectorCertificateSolutionDraft.projector_idempotent_of_member, `Concise.CarriedCertificate.packet_at_eq_orbit], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateSemanticsDraft.code_accepted]),
(`Concise.ProjectorCertificateSolutionDraft.solution_member_history, #[`Concise.ProjectorCertificateSolutionDraft.algebra_in_history, `Concise.ProjectorCertificateSolutionDraft.solution_member, `Concise.ProjectorCertificateSemanticsDraft.code_accepted, `Concise.ProjectorCertificateCoreDraft.accepted, `Concise.MemberGeometry.packet_history], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx])]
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
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificate/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.ProjectorCertificateCoreDraft,
    `Concise.ProjectorCertificateSemanticsDraft,`Concise.ProjectorCertificateSolutionDraft]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms name
    if owner == `Concise.ProjectorCertificateCoreDraft && !axioms.isEmpty then
      throwError "Core axiom leak {name}: {axioms}"
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {name}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificate/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end ProjectorCertificateAudit
#check Concise.ProjectorCertificateCoreDraft.inputFactors
#check Concise.ProjectorCertificateCoreDraft.outputFactors
#check Concise.ProjectorCertificateCoreDraft.formula
#check Concise.ProjectorCertificateCoreDraft.certificate
#check Concise.ProjectorCertificateCoreDraft.certificate_infers
#check Concise.ProjectorCertificateCoreDraft.accepted
#check Concise.ProjectorCertificateCoreDraft.corrupted_rejected
#check Concise.ProjectorCertificateCoreDraft.permutation_of_truth
#check Concise.ProjectorCertificateSemanticsDraft.coreFormula
#check Concise.ProjectorCertificateSemanticsDraft.formula
#check Concise.ProjectorCertificateSemanticsDraft.code
#check Concise.ProjectorCertificateSemanticsDraft.code_accepted
#check Concise.ProjectorCertificateSemanticsDraft.formula_of_accepted
#check Concise.ProjectorCertificateSemanticsDraft.fourValues
#check Concise.ProjectorCertificateSemanticsDraft.factor_of_formula
#check Concise.ProjectorCertificateSemanticsDraft.factor_in_state
#check Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors
#check Concise.ProjectorCertificateSemanticsDraft.outer_product_of_formula
#check Concise.ProjectorCertificateSemanticsDraft.outer_product_of_accepted
#check Concise.ProjectorCertificateSemanticsDraft.rankOne_from_factors
#check Concise.ProjectorCertificateSemanticsDraft.rankOne_of_accepted
#check Concise.ProjectorCertificateSemanticsDraft.projector_product_from_factors
#check Concise.ProjectorCertificateSemanticsDraft.projector_idempotent_from_factors
#check Concise.ProjectorCertificateSemanticsDraft.projector_idempotent_of_accepted
#check Concise.ProjectorCertificateSolutionDraft.packet_products
#check Concise.ProjectorCertificateSolutionDraft.factor_of_member
#check Concise.ProjectorCertificateSolutionDraft.outer_product_of_member
#check Concise.ProjectorCertificateSolutionDraft.rankOne_of_member
#check Concise.ProjectorCertificateSolutionDraft.projector_idempotent_of_member
#check Concise.ProjectorCertificateSolutionDraft.storedVector
#check Concise.ProjectorCertificateSolutionDraft.storedVector_origin
#check Concise.ProjectorCertificateSolutionDraft.storedVector_nat
#check Concise.ProjectorCertificateSolutionDraft.stored_section
#check Concise.ProjectorCertificateSolutionDraft.stored_rankOne
#check Concise.ProjectorCertificateSolutionDraft.HistoryAlgebra
#check Concise.ProjectorCertificateSolutionDraft.algebra_in_history
#check Concise.ProjectorCertificateSolutionDraft.solution_member
#check Concise.ProjectorCertificateSolutionDraft.solution_member_history
