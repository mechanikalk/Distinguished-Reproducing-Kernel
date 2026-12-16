import Lean
import Concise.PowerCertificateSolution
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
  let checks : Array (Name × Array Name × Array Name) := #[(``Concise.PowerCertificateSemantics.power_of_formula, #[``Concise.PowerCertificateSemantics.unit_of_formula, ``Concise.IncidenceCoordinates.multiplication_of_formula, ``Concise.PowerCertificateSemantics.eval_mulRecipe], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateSemantics.power_data, ``Concise.PowerCertificateSemantics.representativePower_data, ``Concise.PowerCertificateSolution.pointPower, ``Concise.PowerCertificateSolution.checked_pointPower]),
(``Concise.PowerCertificateSemantics.power_valid_of_formula, #[``Concise.PowerCertificateSemantics.power_of_formula, ``Concise.PowerCertificateSemantics.valid_mulRecipe, ``Concise.ProjectiveArithmetic.mul_valid], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateSemantics.power_data, ``Concise.PowerCertificateSemantics.representativePower_data, ``Concise.PowerCertificateSolution.pointPower, ``Concise.PowerCertificateSolution.checked_pointPower]),
(``Concise.PowerCertificateSemantics.power_representatives_of_formula, #[``Concise.PowerCertificateSemantics.power_of_formula, ``Concise.ProjectiveArithmetic.Construction.eval_equivalent], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateSemantics.power_data, ``Concise.PowerCertificateSemantics.representativePower_data, ``Concise.PowerCertificateSolution.pointPower, ``Concise.PowerCertificateSolution.checked_pointPower]),
(``Concise.PowerCertificateSemantics.carried_power_of_accepted, #[``checkTraceProofCode_sound_number, ``Concise.CubicCheckerBridge.sentence_meaning, ``Concise.PowerCertificateSemantics.power_of_formula, ``Concise.CarriedArithmetic.carried_construction], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateSemantics.power_data, ``Concise.PowerCertificateSemantics.representativePower_data, ``Concise.PowerCertificateSolution.pointPower, ``Concise.PowerCertificateSolution.checked_pointPower]),
(``Concise.PowerCertificateSemantics.checkedRepresentative_readout, #[``Concise.PowerCertificateSemantics.carried_power_of_formula, ``Concise.PowerCertificateSemantics.power_of_formula], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateSemantics.power_data, ``Concise.PowerCertificateSemantics.representativePower_data, ``Concise.PowerCertificateSolution.pointPower, ``Concise.PowerCertificateSolution.checked_pointPower]),
(``Concise.PowerCertificateSolution.power_of_member, #[``Concise.PowerCertificateSemantics.formula_of_accepted, ``Concise.PowerCertificateSemantics.checkedRepresentative_readout, ``Concise.PowerCertificateSolution.stored_nat], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateSemantics.power_data, ``Concise.PowerCertificateSemantics.representativePower_data, ``Concise.PowerCertificateSolution.pointPower, ``Concise.PowerCertificateSolution.checked_pointPower]),
(``Concise.PowerCertificateSolution.power_in_history, #[``Concise.PowerCertificateSolution.power_of_member, ``Concise.PowerCertificateSolution.stored_section, ``Concise.PowerCertificateSolution.stored_origin, ``Concise.CarriedCertificate.packet_at_eq_orbit], #[``Concise.ProjectiveArithmetic.power, ``Concise.ProjectiveArithmetic.power_readout, ``Concise.ProjectiveArithmetic.mul_coordinates, ``Concise.ProjectiveArithmetic.mul_readout, ``Concise.CarriedArithmetic.state_mul_model, ``Concise.CarriedInterpretation.interpretation, ``Concise.CarriedInterpretation.readout_mul, ``Concise.IncidenceCertificateCore.multiplication_accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateSemantics.power_data, ``Concise.PowerCertificateSemantics.representativePower_data, ``Concise.PowerCertificateSolution.pointPower, ``Concise.PowerCertificateSolution.checked_pointPower]),
(``Concise.PowerCertificateSolution.solution_member_history, #[``Concise.PowerCertificateSolution.power_in_history, ``Concise.PowerCertificateSemantics.code_accepted, ``Concise.PowerCertificateCore.accepted, ``Concise.PowerCertificateCore.unit_accepted, ``Concise.IncidenceCertificateCore.multiplication_accepted], #[])]
  let mut rows : Array Json := #[]
  for (root, required, forbidden) in checks do
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in forbidden do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString), ("required",toJson (required.map Name.toString)), ("forbidden",toJson (forbidden.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2PowerIntegration/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.PowerCertificateCore, `Concise.PowerCertificateSemantics, `Concise.PowerCertificateSolution]
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms n
    if owner == `Concise.PowerCertificateCore && !axioms.isEmpty then
      throwError "Core axiom leak {n}: {axioms}"
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString), ("module",toJson owner.toString), ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")), ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2PowerIntegration/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end PowerAudit

#check Concise.PowerCertificateCore.unitOutput
#check Concise.PowerCertificateCore.unitTarget
#check Concise.PowerCertificateCore.unitFormula
#check Concise.PowerCertificateCore.unitCertificate
#check Concise.PowerCertificateCore.unit_accepted
#check Concise.PowerCertificateCore.formula
#check Concise.PowerCertificateCore.certificate
#check Concise.PowerCertificateCore.certificate_infers
#check Concise.PowerCertificateCore.accepted
#check Concise.PowerCertificateCore.wrong_exponent_rejected
#check Concise.PowerCertificateCore.unit_of_formula
#check Concise.PowerCertificateCore.formulaSize
#check Concise.PowerCertificateCore.formula_size
#check Concise.PowerCertificateSemantics.powerConstruction
#check Concise.PowerCertificateSemantics.unit_exact_syntax
#check Concise.PowerCertificateSemantics.unit_of_formula
#check Concise.PowerCertificateSemantics.eval_mulRecipe
#check Concise.PowerCertificateSemantics.valid_mulRecipe
#check Concise.PowerCertificateSemantics.power_of_formula
#check Concise.PowerCertificateSemantics.power_valid_of_formula
#check Concise.PowerCertificateSemantics.power_representatives_of_formula
#check Concise.PowerCertificateSemantics.power_data
#check Concise.PowerCertificateSemantics.statePower
#check Concise.PowerCertificateSemantics.carried_power_of_formula
#check Concise.PowerCertificateSemantics.representativePower
#check Concise.PowerCertificateSemantics.state_eval_mulRecipe
#check Concise.PowerCertificateSemantics.representativePower_data
#check Concise.PowerCertificateSemantics.formula
#check Concise.PowerCertificateSemantics.code
#check Concise.PowerCertificateSemantics.code_accepted
#check Concise.PowerCertificateSemantics.formula_of_accepted
#check Concise.PowerCertificateSemantics.carried_power_of_accepted
#check Concise.PowerCertificateSemantics.carried_power_finite_of_formula
#check Concise.PowerCertificateSemantics.checkedRepresentative
#check Concise.PowerCertificateSemantics.checkedRepresentative_readout
#check Concise.PowerCertificateSolution.pointPower
#check Concise.PowerCertificateSolution.representativePower_classOf
#check Concise.PowerCertificateSolution.checked_pointPower
#check Concise.PowerCertificateSolution.storedCoordinate
#check Concise.PowerCertificateSolution.stored_origin
#check Concise.PowerCertificateSolution.stored_nat
#check Concise.PowerCertificateSolution.stored_section
#check Concise.PowerCertificateSolution.stored_point_class
#check Concise.PowerCertificateSolution.power_of_member
#check Concise.PowerCertificateSolution.power_member_data
#check Concise.PowerCertificateSolution.HistoryPower
#check Concise.PowerCertificateSolution.power_in_history
#check Concise.PowerCertificateSolution.solution_member
#check Concise.PowerCertificateSolution.solution_member_history
