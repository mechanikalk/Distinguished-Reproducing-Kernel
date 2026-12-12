import NativeIncidenceSolution
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativeAdmittedInputs,
    `NativeCarriedConvolution,
    `NativeChartEquations,
    `NativeCubicCertificate,
    `NativeCubicObstruction,
    `NativeFamilySelection,
    `NativeFiniteSampling,
    `NativeFirstPull,
    `NativeFourFamilySearch,
    `NativeIncidence,
    `NativeIncidenceSolution,
    `NativeOctonionAlgebra,
    `NativeOctonionExclusion,
    `NativeOctonionFano,
    `NativeOctonionProbes,
    `NativeOctonionSampling,
    `NativeProbeChecker,
    `NativeProbeMembership,
    `NativeProfileControl,
    `NativeQuaternion,
    `NativeQuaternionAlgebra,
    `NativeQuaternionObstruction,
    `NativeQuaternionPositive,
    `NativeQuaternionSampling,
    `NativeRealGrid,
    `NativeRealKernel,
    `NativeRealObstruction,
    `NativeRepeatControl,
    `NativeReturnControls,
    `NativeReturnGenerator,
    `NativeReturnLoop,
    `NativeReturnReadings,
    `NativeReturnSolution,
    `NativeSampling,
    `NativeSamplingPolynomial,
    `NativeSamplingPositive,
    `NativeSkewPower]
  for n in cohort do
    unless env.header.moduleNames.contains n do throwError "Missing import {n}"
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
    unless axes.all (fun n => n == `propext || n == `Quot.sound || n == `Classical.choice) do
      throwError "Unexpected axiom in {name}: {axes}"
    match info with
    | .axiomInfo _ => throwError "Unexpected owned axiom {name}"
    | _ => pure ()
    let isTheorem : Bool := match info with | .thmInfo _ => true | _ => false
    if isTheorem then theoremCount := theoremCount + 1
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString),
      ("is_theorem", toJson isTheorem), ("axioms", toJson (axes.map Name.toString))]
  let report := Json.mkObj [("status", toJson "passed"),
    ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("owned_modules", toJson (cohort.map Name.toString)),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-family-selection/incidence-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
