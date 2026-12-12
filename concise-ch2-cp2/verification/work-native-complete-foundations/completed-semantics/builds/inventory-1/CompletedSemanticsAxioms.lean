import NativeCompletedInverseConclusions
import NativeCompletedJointMeaning
import Lean

/-! Small compiled ownership/axiom inventory for the new theorem module.
This does not replace the separately recorded strict proof build. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib")) do
    throwError "Unexpected Mathlib import"
  unless modules.all (fun n => !(n.startsWith "Drk")) do
    throwError "Unexpected original application import"
  let selected := #[`NativeCompletedScalarAlgebra, `NativeCompletedPolynomialMeaning, `NativeCompletedEqualityMeaning, `NativeCompletedReflectionMeaning, `NativeCompletedRationalNormalization, `NativeCompletedGuardedEquality, `NativeCompletedGuardedReflection, `NativeCompletedCheckerSoundness, `NativeCompletedPositiveConclusions, `NativeCompletedInverseConclusions, `NativeCompletedJointMeaning]
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if selected.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  unless names.size > 0 do throwError "Empty ownership inventory"
  let mut rows : Array Json := #[]
  let mut theoremCount : Nat := 0
  for name in names do
    let some info := env.checked.get.find? name | throwError "Missing declaration {name}"
    let axes := (← collectAxioms name).qsort Name.lt
    unless axes.all (fun n => n == `propext || n == `Quot.sound || n == `Classical.choice) do
      throwError "Unexpected axiom in {name}: {axes}"
    match info with
    | .axiomInfo _ => throwError "Unexpected owned axiom {name}"
    | _ => pure ()
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    let owner := env.header.moduleNames[idx]!
    let isTheorem : Bool := match info with | .thmInfo _ => true | _ => false
    if isTheorem then theoremCount := theoremCount + 1
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson owner.toString), ("is_theorem", toJson isTheorem), ("axioms", toJson (axes.map Name.toString))]
  let report := Json.mkObj [("status", toJson "passed"),
    ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-complete-foundations/completed-semantics/owned-axioms.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations, {theoremCount} theorems; no Mathlib or Drk imports"
