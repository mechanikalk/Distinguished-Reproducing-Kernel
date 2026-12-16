import Lean
import Concise.PowerCertificateSolutionDraft
set_option maxHeartbeats 0
open Lean Elab Command
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
namespace PowerAudit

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
  let checks : Array (Name × Array Name × Array Name) := #[(``Concise.PowerCertificateSemanticsDraft.power_of_formula, #[``Concise.PowerCertificateSemanticsDraft.unit_of_formula, ``Concise.IncidenceCoordinates.multiplication_of_formula, ``Concise.PowerCertificateSemanticsDraft.eval_mulRecipe], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateSemanticsDraft.power_data, ``Concise.PowerCertificateSemanticsDraft.representativePower_data, ``Concise.PowerCertificateSolutionDraft.pointPower, ``Concise.PowerCertificateSolutionDraft.checked_pointPower]),
(``Concise.PowerCertificateSemanticsDraft.power_valid_of_formula, #[``Concise.PowerCertificateSemanticsDraft.power_of_formula, ``Concise.PowerCertificateSemanticsDraft.valid_mulRecipe, ``Concise.ProjectiveArithmetic.mul_valid], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateSemanticsDraft.power_data, ``Concise.PowerCertificateSemanticsDraft.representativePower_data, ``Concise.PowerCertificateSolutionDraft.pointPower, ``Concise.PowerCertificateSolutionDraft.checked_pointPower]),
(``Concise.PowerCertificateSemanticsDraft.power_representatives_of_formula, #[``Concise.PowerCertificateSemanticsDraft.power_of_formula, ``Concise.ProjectiveArithmetic.Construction.eval_equivalent], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateSemanticsDraft.power_data, ``Concise.PowerCertificateSemanticsDraft.representativePower_data, ``Concise.PowerCertificateSolutionDraft.pointPower, ``Concise.PowerCertificateSolutionDraft.checked_pointPower]),
(``Concise.PowerCertificateSemanticsDraft.carried_power_of_accepted, #[``checkTraceProofCode_sound_number, ``Concise.CubicCheckerBridge.sentence_meaning, ``Concise.PowerCertificateSemanticsDraft.power_of_formula, ``Concise.CarriedArithmetic.carried_construction], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateSemanticsDraft.power_data, ``Concise.PowerCertificateSemanticsDraft.representativePower_data, ``Concise.PowerCertificateSolutionDraft.pointPower, ``Concise.PowerCertificateSolutionDraft.checked_pointPower]),
(``Concise.PowerCertificateSemanticsDraft.checkedRepresentative_readout, #[``Concise.PowerCertificateSemanticsDraft.carried_power_of_formula, ``Concise.PowerCertificateSemanticsDraft.power_of_formula], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateSemanticsDraft.power_data, ``Concise.PowerCertificateSemanticsDraft.representativePower_data, ``Concise.PowerCertificateSolutionDraft.pointPower, ``Concise.PowerCertificateSolutionDraft.checked_pointPower]),
(``Concise.PowerCertificateSolutionDraft.power_of_member, #[``Concise.PowerCertificateSemanticsDraft.formula_of_accepted, ``Concise.PowerCertificateSemanticsDraft.checkedRepresentative_readout, ``Concise.PowerCertificateSolutionDraft.stored_nat], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateSemanticsDraft.power_data, ``Concise.PowerCertificateSemanticsDraft.representativePower_data, ``Concise.PowerCertificateSolutionDraft.pointPower, ``Concise.PowerCertificateSolutionDraft.checked_pointPower]),
(``Concise.PowerCertificateSolutionDraft.power_in_history, #[``Concise.PowerCertificateSolutionDraft.power_of_member, ``Concise.PowerCertificateSolutionDraft.stored_section, ``Concise.PowerCertificateSolutionDraft.stored_origin, ``Concise.CarriedCertificate.packet_at_eq_orbit], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateSemanticsDraft.power_data, ``Concise.PowerCertificateSemanticsDraft.representativePower_data, ``Concise.PowerCertificateSolutionDraft.pointPower, ``Concise.PowerCertificateSolutionDraft.checked_pointPower]),
(``Concise.PowerCertificateSolutionDraft.solution_member_history, #[``Concise.PowerCertificateSolutionDraft.power_in_history, ``Concise.PowerCertificateSemanticsDraft.code_accepted, ``Concise.PowerCertificateCoreDraft.accepted, ``Concise.PowerCertificateCoreDraft.unit_accepted, ``Concise.IncidenceCertificateCore.multiplication_accepted], #[])]
  let mut rows : Array Json := #[]
  for (root, required, forbidden) in checks do
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in forbidden do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString), ("required",toJson (required.map Name.toString)), ("forbidden",toJson (forbidden.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2PowerCertificate/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.PowerCertificateCoreDraft, `Concise.PowerCertificateSemanticsDraft, `Concise.PowerCertificateSolutionDraft]
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms n
    if owner == `Concise.PowerCertificateCoreDraft && !axioms.isEmpty then
      throwError "Core axiom leak {n}: {axioms}"
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString), ("module",toJson owner.toString), ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")), ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2PowerCertificate/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end PowerAudit

#check Concise.PowerCertificateCoreDraft.unitOutput
#check Concise.PowerCertificateCoreDraft.unitTarget
#check Concise.PowerCertificateCoreDraft.unitFormula
#check Concise.PowerCertificateCoreDraft.unitCertificate
#check Concise.PowerCertificateCoreDraft.unit_accepted
#check Concise.PowerCertificateCoreDraft.formula
#check Concise.PowerCertificateCoreDraft.certificate
#check Concise.PowerCertificateCoreDraft.certificate_infers
#check Concise.PowerCertificateCoreDraft.accepted
#check Concise.PowerCertificateCoreDraft.wrong_exponent_rejected
#check Concise.PowerCertificateCoreDraft.unit_of_formula
#check Concise.PowerCertificateCoreDraft.formulaSize
#check Concise.PowerCertificateCoreDraft.formula_size
#check Concise.PowerCertificateSemanticsDraft.powerConstruction
#check Concise.PowerCertificateSemanticsDraft.unit_exact_syntax
#check Concise.PowerCertificateSemanticsDraft.unit_of_formula
#check Concise.PowerCertificateSemanticsDraft.eval_mulRecipe
#check Concise.PowerCertificateSemanticsDraft.valid_mulRecipe
#check Concise.PowerCertificateSemanticsDraft.power_of_formula
#check Concise.PowerCertificateSemanticsDraft.power_valid_of_formula
#check Concise.PowerCertificateSemanticsDraft.power_representatives_of_formula
#check Concise.PowerCertificateSemanticsDraft.power_data
#check Concise.PowerCertificateSemanticsDraft.statePower
#check Concise.PowerCertificateSemanticsDraft.carried_power_of_formula
#check Concise.PowerCertificateSemanticsDraft.representativePower
#check Concise.PowerCertificateSemanticsDraft.state_eval_mulRecipe
#check Concise.PowerCertificateSemanticsDraft.representativePower_data
#check Concise.PowerCertificateSemanticsDraft.formula
#check Concise.PowerCertificateSemanticsDraft.code
#check Concise.PowerCertificateSemanticsDraft.code_accepted
#check Concise.PowerCertificateSemanticsDraft.formula_of_accepted
#check Concise.PowerCertificateSemanticsDraft.carried_power_of_accepted
#check Concise.PowerCertificateSemanticsDraft.carried_power_finite_of_formula
#check Concise.PowerCertificateSemanticsDraft.checkedRepresentative
#check Concise.PowerCertificateSemanticsDraft.checkedRepresentative_readout
#check Concise.PowerCertificateSolutionDraft.pointPower
#check Concise.PowerCertificateSolutionDraft.representativePower_classOf
#check Concise.PowerCertificateSolutionDraft.checked_pointPower
#check Concise.PowerCertificateSolutionDraft.storedCoordinate
#check Concise.PowerCertificateSolutionDraft.stored_origin
#check Concise.PowerCertificateSolutionDraft.stored_nat
#check Concise.PowerCertificateSolutionDraft.stored_section
#check Concise.PowerCertificateSolutionDraft.stored_point_class
#check Concise.PowerCertificateSolutionDraft.power_of_member
#check Concise.PowerCertificateSolutionDraft.power_member_data
#check Concise.PowerCertificateSolutionDraft.HistoryPower
#check Concise.PowerCertificateSolutionDraft.power_in_history
#check Concise.PowerCertificateSolutionDraft.solution_member
#check Concise.PowerCertificateSolutionDraft.solution_member_history
