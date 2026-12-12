import NativeGaussianComplexBridge
import Lean

/-! Focused inventory of the new legacy comparison module, not a claim that
the imported complex realization is free of Mathlib or Lean axioms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `NativeGaussianComplexBridge then some n else none).toArray.qsort Name.lt
  unless names.size > 0 do throwError "Empty ownership inventory"
  let mut rows : Array Json := #[]
  let mut theoremCount : Nat := 0
  for name in names do
    let some info := env.checked.get.find? name | throwError "Missing declaration {name}"
    let axes := (← collectAxioms name).qsort Name.lt
    unless axes.all (fun n => n == `propext || n == `Quot.sound || n == `Classical.choice) do
      throwError "Unexpected axiom in {name}: {axes}"
    let isTheorem : Bool := match info with | .thmInfo _ => true | _ => false
    if isTheorem then theoremCount := theoremCount + 1
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("is_theorem", toJson isTheorem), ("axioms", toJson (axes.map Name.toString))]
  let report := Json.mkObj [("status", toJson "passed"),
    ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-datum-foundations/full-datum-bridge/owned-axioms.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations and {theoremCount} theorems; legacy complex imports retained"
