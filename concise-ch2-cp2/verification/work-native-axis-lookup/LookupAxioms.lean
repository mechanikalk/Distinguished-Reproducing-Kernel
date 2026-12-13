import NativeLookupSolution
import Lean

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativeLookupPosition,
    `NativeLookupReturn,
    `NativeLookupRows,
    `NativeLookupSix,
    `NativeLookupSolution]
  let axiomFree : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.earlier_key,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.position,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.visible,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.byLocation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.conditional_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.rows_iff_solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.six_iff_inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.verification,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.returned_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.strengthened_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.same_support,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.still_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.strengthened_values,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.same_models,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Serial.at_position,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Back.input,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.ThreeBack.pressure,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.RowEquation.back,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.pressure_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.threeBack_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.rowEquation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.selected_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.byLocation_six,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Six.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Six.pressure,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.pressure_six,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.six_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.byLocation_pressure,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.recover_inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.fold_by_location,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.all_steps,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.one_certificate_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.recovered_support,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.close_rows]
  let intrinsicProofs : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.earlier_key,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.position,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.visible,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Serial.at_position,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Back.input,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Six.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.selected_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.RowEquation.back,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.ThreeBack.pressure,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Six.pressure]
  let mut allProofs : Std.HashSet Name := {}
  let mut paths : Array Json := #[]
  for root in axiomFree do
    let some (.thmInfo _) := env.checked.get.find? root | throwError "Missing proof {root}"
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    for n in deps.visited.toList do
      let label := n.toString
      if intrinsicProofs.contains root && ["Axis.Hit", "Axis.EqualSignal", "Axis.Frame",
          "Axis.Bare", "Axis.Solution", "Axis.Statement", "Axis.Machine", "LocalBook.Pressure.",
          "LocalBook.Three", "LocalBook.PointCheck.", "LocalCheck.", "NativeClosureProof.check"].any
            (fun s => label.contains s) then throwError "Shortcut {n} in {root}"
      if ["Concise.NativeCompleted", "Concise.NativeCauchyScalarInverse.", "Concise.NativeSelection.",
          "Concise.NativeRelationSelection.", "Concise.NativeIncidencePlane.ChartMap",
          "Concise.NativeIncidenceDiagram.AxisData", "Concise.NativeIncidenceDiagram.MarkedChart"].any
            (fun s => label.startsWith s) then throwError "Model {n} in {root}"
    for n in deps.visited.toList do
      allProofs := allProofs.insert n
    let cs := deps.visited.toList.filter (fun n => n.toString.contains "Concise.")
    paths := paths.push <| Json.mkObj [("root", toJson root.toString),
      ("all_dependencies",toJson ((deps.visited.toList.toArray.qsort Name.lt).map Name.toString)),
      ("project_dependencies", toJson ((cs.toArray.qsort Name.lt).map Name.toString))]
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if cohort.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  unless names.size > 0 do throwError "Empty ownership inventory"
  let mut rows : Array Json := #[]
  let mut theoremCount : Nat := 0
  for name in names do
    let some info := env.checked.get.find? name | throwError "Missing declaration {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing module {name}"
    let axes := (← collectAxioms name).qsort Name.lt
    unless axes.isEmpty do
      throwError "Unexpected axiom in {name}: {axes}"
    match info with
    | .axiomInfo _ => throwError "Unexpected owned axiom {name}"
    | _ => pure ()
    let isTheorem : Bool := match info with | .thmInfo _ => true | _ => false
    if isTheorem then theoremCount := theoremCount + 1
    let statement ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr info.type).pretty 110
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString),
      ("type", toJson statement), ("is_theorem", toJson isTheorem), ("axioms", toJson (axes.map Name.toString))]
  let mut inventory : Array Json := #[]
  for name in allProofs.toList.toArray.qsort Name.lt do
    let some info := env.checked.get.find? name | throwError "No dependency {name}"
    let idx := env.getModuleIdxFor? name
    let source := match idx with
      | some i => env.header.moduleNames[i]!.toString
      | none => "kernel"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quotient"
      | .opaqueInfo _ => "opaque"
    let statement ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr info.type).pretty 110
    inventory := inventory.push <| Json.mkObj [("name", toJson name.toString), ("module", toJson source),
      ("kind", toJson kind), ("type", toJson statement)]
  let report := Json.mkObj [("status", toJson "passed"),
    ("intrinsic_proofs", toJson (intrinsicProofs.map Name.toString)),
    ("transitive_inventory", Json.arr inventory),
    ("constructive", toJson (axiomFree.map Name.toString)),
    ("dependency_checks", Json.arr paths), ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("owned_modules", toJson (cohort.map Name.toString)),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-axis-lookup/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
