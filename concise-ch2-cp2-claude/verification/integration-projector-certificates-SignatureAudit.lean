import Lean
import Concise.ProjectorCertificateSolution
import Concise.TraceProjectors
import Concise.ProjectorCertificateSolutionDraft
import Concise.TraceProjectorDraft
set_option maxHeartbeats 0
open Lean Elab Command Meta
namespace ProjectorCertificateSignatures

def renameName (n : Name) : Name :=
  let n := n.replacePrefix `Concise.ProjectorCertificateCoreDraft `Concise.ProjectorCertificateCore
  let n := n.replacePrefix `Concise.ProjectorCertificateSemanticsDraft `Concise.ProjectorCertificateSemantics
  let n := n.replacePrefix `Concise.ProjectorCertificateSolutionDraft `Concise.ProjectorCertificateSolution
  n.replacePrefix `Concise.TraceProjectorDraft `Concise.TraceProjectors

def renameType (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renameName n) us)
    | _ => none) e

run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[(`Concise.ProjectorCertificateCoreDraft.inputFactors, `Concise.ProjectorCertificateCore.inputFactors),
(`Concise.ProjectorCertificateCoreDraft.outputFactors, `Concise.ProjectorCertificateCore.outputFactors),
(`Concise.ProjectorCertificateCoreDraft.formula, `Concise.ProjectorCertificateCore.formula),
(`Concise.ProjectorCertificateCoreDraft.certificate, `Concise.ProjectorCertificateCore.certificate),
(`Concise.ProjectorCertificateCoreDraft.certificate_infers, `Concise.ProjectorCertificateCore.certificate_infers),
(`Concise.ProjectorCertificateCoreDraft.accepted, `Concise.ProjectorCertificateCore.accepted),
(`Concise.ProjectorCertificateCoreDraft.corrupted_rejected, `Concise.ProjectorCertificateCore.corrupted_rejected),
(`Concise.ProjectorCertificateCoreDraft.permutation_of_truth, `Concise.ProjectorCertificateCore.permutation_of_truth),
(`Concise.ProjectorCertificateSemanticsDraft.coreFormula, `Concise.ProjectorCertificateSemantics.coreFormula),
(`Concise.ProjectorCertificateSemanticsDraft.formula, `Concise.ProjectorCertificateSemantics.formula),
(`Concise.ProjectorCertificateSemanticsDraft.code, `Concise.ProjectorCertificateSemantics.code),
(`Concise.ProjectorCertificateSemanticsDraft.code_accepted, `Concise.ProjectorCertificateSemantics.code_accepted),
(`Concise.ProjectorCertificateSemanticsDraft.formula_of_accepted, `Concise.ProjectorCertificateSemantics.formula_of_accepted),
(`Concise.ProjectorCertificateSemanticsDraft.fourValues, `Concise.ProjectorCertificateSemantics.fourValues),
(`Concise.ProjectorCertificateSemanticsDraft.factor_of_formula, `Concise.ProjectorCertificateSemantics.factor_of_formula),
(`Concise.ProjectorCertificateSemanticsDraft.factor_in_state, `Concise.ProjectorCertificateSemantics.factor_in_state),
(`Concise.ProjectorCertificateSemanticsDraft.outer_product_from_factors, `Concise.ProjectorCertificateSemantics.outer_product_from_factors),
(`Concise.ProjectorCertificateSemanticsDraft.outer_product_of_formula, `Concise.ProjectorCertificateSemantics.outer_product_of_formula),
(`Concise.ProjectorCertificateSemanticsDraft.outer_product_of_accepted, `Concise.ProjectorCertificateSemantics.outer_product_of_accepted),
(`Concise.ProjectorCertificateSemanticsDraft.rankOne_from_factors, `Concise.ProjectorCertificateSemantics.rankOne_from_factors),
(`Concise.ProjectorCertificateSemanticsDraft.rankOne_of_accepted, `Concise.ProjectorCertificateSemantics.rankOne_of_accepted),
(`Concise.ProjectorCertificateSemanticsDraft.projector_product_from_factors, `Concise.ProjectorCertificateSemantics.projector_product_from_factors),
(`Concise.ProjectorCertificateSemanticsDraft.projector_idempotent_from_factors, `Concise.ProjectorCertificateSemantics.projector_idempotent_from_factors),
(`Concise.ProjectorCertificateSemanticsDraft.projector_idempotent_of_accepted, `Concise.ProjectorCertificateSemantics.projector_idempotent_of_accepted),
(`Concise.ProjectorCertificateSolutionDraft.packet_products, `Concise.ProjectorCertificateSolution.packet_products),
(`Concise.ProjectorCertificateSolutionDraft.factor_of_member, `Concise.ProjectorCertificateSolution.factor_of_member),
(`Concise.ProjectorCertificateSolutionDraft.outer_product_of_member, `Concise.ProjectorCertificateSolution.outer_product_of_member),
(`Concise.ProjectorCertificateSolutionDraft.rankOne_of_member, `Concise.ProjectorCertificateSolution.rankOne_of_member),
(`Concise.ProjectorCertificateSolutionDraft.projector_idempotent_of_member, `Concise.ProjectorCertificateSolution.projector_idempotent_of_member),
(`Concise.ProjectorCertificateSolutionDraft.storedVector, `Concise.ProjectorCertificateSolution.storedVector),
(`Concise.ProjectorCertificateSolutionDraft.storedVector_origin, `Concise.ProjectorCertificateSolution.storedVector_origin),
(`Concise.ProjectorCertificateSolutionDraft.storedVector_nat, `Concise.ProjectorCertificateSolution.storedVector_nat),
(`Concise.ProjectorCertificateSolutionDraft.stored_section, `Concise.ProjectorCertificateSolution.stored_section),
(`Concise.ProjectorCertificateSolutionDraft.stored_rankOne, `Concise.ProjectorCertificateSolution.stored_rankOne),
(`Concise.ProjectorCertificateSolutionDraft.HistoryAlgebra, `Concise.ProjectorCertificateSolution.HistoryAlgebra),
(`Concise.ProjectorCertificateSolutionDraft.algebra_in_history, `Concise.ProjectorCertificateSolution.algebra_in_history),
(`Concise.ProjectorCertificateSolutionDraft.solution_member, `Concise.ProjectorCertificateSolution.solution_member),
(`Concise.ProjectorCertificateSolutionDraft.solution_member_history, `Concise.ProjectorCertificateSolution.solution_member_history),
(`Concise.TraceProjectorDraft.Operator, `Concise.TraceProjectors.Operator),
(`Concise.TraceProjectorDraft.dualRow, `Concise.TraceProjectors.dualRow),
(`Concise.TraceProjectorDraft.rankOne, `Concise.TraceProjectors.rankOne),
(`Concise.TraceProjectorDraft.projector, `Concise.TraceProjectors.projector),
(`Concise.TraceProjectorDraft.centered, `Concise.TraceProjectors.centered),
(`Concise.TraceProjectorDraft.SelfAdjoint, `Concise.TraceProjectors.SelfAdjoint),
(`Concise.TraceProjectorDraft.SpecialUnitaryCondition, `Concise.TraceProjectors.SpecialUnitaryCondition),
(`Concise.TraceProjectorDraft.dualRow_dot, `Concise.TraceProjectors.dualRow_dot),
(`Concise.TraceProjectorDraft.dot_dualRow, `Concise.TraceProjectors.dot_dualRow),
(`Concise.TraceProjectorDraft.rankOne_action, `Concise.TraceProjectors.rankOne_action),
(`Concise.TraceProjectorDraft.rankOne_trace, `Concise.TraceProjectors.rankOne_trace),
(`Concise.TraceProjectorDraft.rankOne_mul, `Concise.TraceProjectors.rankOne_mul),
(`Concise.TraceProjectorDraft.projector_action, `Concise.TraceProjectors.projector_action),
(`Concise.TraceProjectorDraft.projector_discarded, `Concise.TraceProjectors.projector_discarded),
(`Concise.TraceProjectorDraft.projector_idempotent, `Concise.TraceProjectors.projector_idempotent),
(`Concise.TraceProjectorDraft.projector_trace, `Concise.TraceProjectors.projector_trace),
(`Concise.TraceProjectorDraft.centered_trace, `Concise.TraceProjectors.centered_trace),
(`Concise.TraceProjectorDraft.projector_scale, `Concise.TraceProjectors.projector_scale),
(`Concise.TraceProjectorDraft.projector_selfAdjoint, `Concise.TraceProjectors.projector_selfAdjoint),
(`Concise.TraceProjectorDraft.centered_selfAdjoint, `Concise.TraceProjectors.centered_selfAdjoint),
(`Concise.TraceProjectorDraft.imaginary_centered_specialUnitary, `Concise.TraceProjectors.imaginary_centered_specialUnitary),
(`Concise.TraceProjectorDraft.projector_pair_trace, `Concise.TraceProjectors.projector_pair_trace),
(`Concise.TraceProjectorDraft.centered_pair_trace, `Concise.TraceProjectors.centered_pair_trace),
(`Concise.TraceProjectorDraft.nonisotropic_ne_zero, `Concise.TraceProjectors.nonisotropic_ne_zero),
(`Concise.TraceProjectorDraft.projector_of_same_ray, `Concise.TraceProjectors.projector_of_same_ray),
(`Concise.TraceProjectorDraft.projector_descent, `Concise.TraceProjectors.projector_descent),
(`Concise.TraceProjectorDraft.pair_modulus_as_projector_trace, `Concise.TraceProjectors.pair_modulus_as_projector_trace),
(`Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.TraceProjectors.triangle_projector_trace)]
  let moved := #[`Concise.TraceProjectors.Operator, `Concise.TraceProjectors.dualRow,
    `Concise.TraceProjectors.rankOne, `Concise.TraceProjectors.projector,
    `Concise.TraceProjectors.dualRow_dot]
  let mut rows : Array Json := #[]
  for (oldName, newName) in pairs do
    let some oldInfo := env.checked.get.find? oldName | throwError "Missing old {oldName}"
    let some newInfo := env.checked.get.find? newName | throwError "Missing new {newName}"
    unless oldInfo.levelParams == newInfo.levelParams do
      throwError "Changed universe parameters {oldName} -> {newName}"
    let expected := renameType oldInfo.type
    let rawEqual := expected == newInfo.type
    unless rawEqual do
      unless (← liftTermElabM (withTransparency .all (isDefEq expected newInfo.type))) do
        throwError "Changed signature {oldName} -> {newName}"
      logInfo m!"Definitionally equal instance expression: {oldName} -> {newName}"
      logInfo m!"Old expression: {repr expected}"
      logInfo m!"New expression: {repr newInfo.type}"
    let some idx := env.getModuleIdxFor? newName | throwError "Missing module owner {newName}"
    let owner := env.header.moduleNames[idx]!
    if moved.contains newName then
      unless owner == `Concise.TraceProjectorData do throwError "Wrong relocated owner {newName}: {owner}"
    else if (`Concise.TraceProjectors).isPrefixOf newName then
      unless owner == `Concise.TraceProjectors do throwError "Wrong retained owner {newName}: {owner}"
    rows := rows.push (Json.mkObj [("old",toJson oldName.toString),
      ("canonical",toJson newName.toString), ("owner",toJson owner.toString),
      ("raw_type_equal_after_namespace_rename",toJson rawEqual),
      ("definitionally_equal_after_namespace_rename",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificateIntegration/signature-comparison.json" (Json.arr rows).pretty
  logInfo m!"Compared {rows.size} compiled signatures and checked relocated ownership"
end ProjectorCertificateSignatures
