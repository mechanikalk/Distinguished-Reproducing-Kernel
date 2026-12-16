import NativeJointNontriviality
import NativeJointNontrivialityMeaning
import NativeJointNontrivialityCode
import NativeJointNontrivialityMembership
import Lean

/-! Complete compiled module-ownership inventory with Lean's builtin axiom
collector. Semantic imports intentionally include Mathlib/Drk. This is not a
full TYPE/BODY dependency graph or a rebuild of the four proof modules. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let selected := #[`NativeJointNontriviality, `NativeJointNontrivialityMeaning,
    `NativeJointNontrivialityCode, `NativeJointNontrivialityMembership]
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if selected.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  let mut rows : Array Json := #[]
  let mut theoremCount : Nat := 0
  for name in names do
    let some info := env.checked.get.find? name | throwError "Missing declaration {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner {name}"
    let owner := env.header.moduleNames[idx]!
    let axes := (← collectAxioms name).qsort Name.lt
    unless axes.all (fun n => n == `propext || n == `Quot.sound || n == `Classical.choice) do
      throwError "Unexpected custom or sorry axiom in {name}: {axes}"
    match info with
    | .axiomInfo _ => throwError "Owned axiom declaration {name}"
    | _ => pure ()
    let isTheorem : Bool := match info with | .thmInfo _ => true | _ => false
    if isTheorem then theoremCount := theoremCount + 1
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson owner.toString), ("is_theorem", toJson isTheorem),
      ("axioms", toJson (axes.map Name.toString))]
  for owner in selected do
    unless names.any (fun n => match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]! == owner
      | none => false) do
      throwError "Empty ownership inventory for {owner}"
  let report := Json.mkObj [("status", toJson "passed"),
    ("selected_modules", toJson (selected.map Name.toString)),
    ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("actual_imports", toJson (env.header.moduleNames.map Name.toString)),
    ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-foundations/nontriviality/inventory-1/owned-axioms.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations, {theoremCount} theorems; only the standard three axioms allowed"
