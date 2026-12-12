import Lean
import Concise.ProjectorCertificateSolution
import Concise.TraceProjectors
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
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.ProjectorCertificateCore.accepted, #[`Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProductCertificateCore.certificateFor_infers_of_checked, `Concise.CubicCheckerCore.check_of_infer], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx]),
(`Concise.ProjectorCertificateSemantics.formula_of_accepted, #[`Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Concise.CubicCheckerBridge.sentence_meaning], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSemantics.factor_of_formula, #[`Concise.ProjectiveInterpretation.complex_product_of_formula, `Concise.ProductCertificateCore.product_of_formula, `Concise.ProductCertificateCore.permutation_of_formula], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSemantics.outer_product_of_accepted, #[`Concise.ProjectorCertificateSemantics.formula_of_accepted, `Concise.ProjectorCertificateSemantics.factor_of_formula, `Concise.ProjectorCertificateSemantics.outer_product_from_factors, `Matrix.vecMulVec, `dotProduct, `Finset.sum_congr, `Finset.sum_mul], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSemantics.rankOne_of_accepted, #[`Concise.ProjectorCertificateSemantics.formula_of_accepted, `Concise.ProjectorCertificateSemantics.factor_of_formula, `Concise.ProjectorCertificateSemantics.rankOne_from_factors, `Concise.ProjectorCertificateSemantics.outer_product_from_factors, `Concise.TraceProjectors.dualRow_dot], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSemantics.projector_idempotent_of_accepted, #[`Concise.ProjectorCertificateSemantics.formula_of_accepted, `Concise.ProjectorCertificateSemantics.factor_of_formula, `Concise.ProjectorCertificateSemantics.projector_idempotent_from_factors, `Concise.ProjectorCertificateSemantics.projector_product_from_factors, `Concise.ProjectorCertificateSemantics.outer_product_from_factors], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSolution.factor_of_member, #[`Concise.ProjectorCertificateSolution.packet_products, `Concise.CarriedCertificate.product_of_member, `Concise.CarriedInterpretation.interpretation, `Concise.CarriedInterpretation.readout_evaluate, `Concise.ProductSolution.product_of_accepted], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSolution.outer_product_of_member, #[`Concise.ProjectorCertificateSolution.factor_of_member, `Concise.ProjectorCertificateSemantics.outer_product_from_factors, `Matrix.vecMulVec, `dotProduct, `Finset.sum_congr, `Finset.sum_mul], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSolution.rankOne_of_member, #[`Concise.ProjectorCertificateSolution.factor_of_member, `Concise.ProjectorCertificateSemantics.rankOne_from_factors, `Concise.ProjectorCertificateSemantics.outer_product_from_factors, `Concise.TraceProjectors.dualRow_dot], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSolution.projector_idempotent_of_member, #[`Concise.ProjectorCertificateSolution.factor_of_member, `Concise.ProjectorCertificateSemantics.projector_idempotent_from_factors, `Concise.ProjectorCertificateSemantics.projector_product_from_factors, `Concise.ProjectorCertificateSemantics.outer_product_from_factors], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSolution.stored_rankOne, #[`Concise.ProjectorCertificateSolution.rankOne_of_member, `Concise.ProjectorCertificateSolution.storedVector, `Concise.StoredFactorTransport.packetValues], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSolution.algebra_in_history, #[`Concise.ProjectorCertificateSolution.stored_rankOne, `Concise.ProjectorCertificateSolution.storedVector_nat, `Concise.ProjectorCertificateSolution.stored_section, `Concise.ProjectorCertificateSolution.projector_idempotent_of_member, `Concise.CarriedCertificate.packet_at_eq_orbit], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx, `Concise.ProjectorCertificateCore.accepted, `Concise.ProjectorCertificateCore.certificate_infers, `Concise.ProjectorCertificateSemantics.code_accepted]),
(`Concise.ProjectorCertificateSolution.solution_member_history, #[`Concise.ProjectorCertificateSolution.algebra_in_history, `Concise.ProjectorCertificateSolution.solution_member, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.ProjectorCertificateCore.accepted, `Concise.MemberGeometry.packet_history], #[`Concise.TraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.TraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx]),
(`Concise.TraceProjectors.rankOne_mul, #[`Concise.ProjectorCertificateSemantics.rankOne_of_accepted, `Concise.ProjectorCertificateSemantics.factor_of_formula, `Concise.ProjectorCertificateSemantics.outer_product_from_factors, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.ProjectorCertificateCore.accepted], #[`Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx]),
(`Concise.TraceProjectors.projector_idempotent, #[`Concise.ProjectorCertificateSemantics.projector_idempotent_of_accepted, `Concise.ProjectorCertificateSemantics.factor_of_formula, `Concise.ProjectorCertificateSemantics.outer_product_from_factors, `Concise.ProjectorCertificateSemantics.code_accepted, `Concise.ProjectorCertificateCore.accepted], #[`Concise.GenericTraceProjectors.rankOne_mul, `Matrix.vecMulVec_mul_vecMulVec, `Matrix.vecMulVec_mul, `Matrix.mul_vecMulVec, `Concise.GenericTraceProjectors.projector_idempotent, `sorryAx])]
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
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificateIntegration/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.ProjectorCertificateCore,
    `Concise.ProjectorCertificateSemantics,`Concise.ProjectorCertificateSolution,
    `Concise.TraceProjectorData,`Concise.TraceProjectors]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms name
    if owner == `Concise.ProjectorCertificateCore && !axioms.isEmpty then
      throwError "Core axiom leak {name}: {axioms}"
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {name}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificateIntegration/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end ProjectorCertificateAudit
#check Concise.ProjectorCertificateCore.inputFactors
#check Concise.ProjectorCertificateCore.outputFactors
#check Concise.ProjectorCertificateCore.formula
#check Concise.ProjectorCertificateCore.certificate
#check Concise.ProjectorCertificateCore.certificate_infers
#check Concise.ProjectorCertificateCore.accepted
#check Concise.ProjectorCertificateCore.corrupted_rejected
#check Concise.ProjectorCertificateCore.permutation_of_truth
#check Concise.ProjectorCertificateSemantics.coreFormula
#check Concise.ProjectorCertificateSemantics.formula
#check Concise.ProjectorCertificateSemantics.code
#check Concise.ProjectorCertificateSemantics.code_accepted
#check Concise.ProjectorCertificateSemantics.formula_of_accepted
#check Concise.ProjectorCertificateSemantics.fourValues
#check Concise.ProjectorCertificateSemantics.factor_of_formula
#check Concise.ProjectorCertificateSemantics.factor_in_state
#check Concise.ProjectorCertificateSemantics.outer_product_from_factors
#check Concise.ProjectorCertificateSemantics.outer_product_of_formula
#check Concise.ProjectorCertificateSemantics.outer_product_of_accepted
#check Concise.ProjectorCertificateSemantics.rankOne_from_factors
#check Concise.ProjectorCertificateSemantics.rankOne_of_accepted
#check Concise.ProjectorCertificateSemantics.projector_product_from_factors
#check Concise.ProjectorCertificateSemantics.projector_idempotent_from_factors
#check Concise.ProjectorCertificateSemantics.projector_idempotent_of_accepted
#check Concise.ProjectorCertificateSolution.packet_products
#check Concise.ProjectorCertificateSolution.factor_of_member
#check Concise.ProjectorCertificateSolution.outer_product_of_member
#check Concise.ProjectorCertificateSolution.rankOne_of_member
#check Concise.ProjectorCertificateSolution.projector_idempotent_of_member
#check Concise.ProjectorCertificateSolution.storedVector
#check Concise.ProjectorCertificateSolution.storedVector_origin
#check Concise.ProjectorCertificateSolution.storedVector_nat
#check Concise.ProjectorCertificateSolution.stored_section
#check Concise.ProjectorCertificateSolution.stored_rankOne
#check Concise.ProjectorCertificateSolution.HistoryAlgebra
#check Concise.ProjectorCertificateSolution.algebra_in_history
#check Concise.ProjectorCertificateSolution.solution_member
#check Concise.ProjectorCertificateSolution.solution_member_history
