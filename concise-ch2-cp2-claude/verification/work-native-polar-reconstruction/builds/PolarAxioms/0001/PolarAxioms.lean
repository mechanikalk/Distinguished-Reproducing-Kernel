import NativePolarSolution
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativePolarAddition,
    `NativePolarApproximation,
    `NativePolarArithmetic,
    `NativePolarAxis,
    `NativePolarChords,
    `NativePolarCodeBounds,
    `NativePolarCodeCoverage,
    `NativePolarCodeEval,
    `NativePolarCodeGraphs,
    `NativePolarCodes,
    `NativePolarCover,
    `NativePolarDecoding,
    `NativePolarDenominators,
    `NativePolarDensity,
    `NativePolarDiagonal,
    `NativePolarFinite,
    `NativePolarFoundations,
    `NativePolarFourDirections,
    `NativePolarHistory,
    `NativePolarInside,
    `NativePolarIntercepts,
    `NativePolarLabels,
    `NativePolarLanguage,
    `NativePolarLimitControl,
    `NativePolarLimitTest,
    `NativePolarLimits,
    `NativePolarMetric,
    `NativePolarOperators,
    `NativePolarOrientation,
    `NativePolarPencils,
    `NativePolarRadius,
    `NativePolarRecognition,
    `NativePolarReconstruction,
    `NativePolarReturn,
    `NativePolarRigidity,
    `NativePolarRigidityCore,
    `NativePolarSaturation,
    `NativePolarSelection,
    `NativePolarSolution,
    `NativePolarSquareBound,
    `NativePolarSquareGrid,
    `NativePolarStreams,
    `NativePolarTerms,
    `NativePolarTolerance,
    `NativePolarTranslations,
    `NativePolarTransport]
  for n in cohort do
    unless env.header.moduleNames.contains n do throwError "Missing import {n}"
  let pureNames : List Name := [
    `Concise.NativeIncidenceDiagram.GaussianTerm.Draw,
    `Concise.NativeIncidenceDiagram.GaussianCode.Eval,
    `Concise.NativeIncidenceDiagram.GaussianCode.Near,
    `Concise.NativeIncidenceDiagram.Encoded,
    `Concise.NativeIncidenceDiagram.Within,
    `Concise.NativeIncidenceDiagram.Tends,
    `Concise.NativeIncidenceDiagram.Pencils,
    `Concise.NativeIncidenceDiagram.GeometricDrawings,
    `Concise.NativeIncidenceDiagram.CodedCauchy,
    `Concise.NativeIncidenceDiagram.DrawingLimits,
    `Concise.NativeIncidenceDiagram.Calibrates,
    `Concise.NativeIncidenceDiagram.Compatible,
    `Concise.NativeIncidenceDiagram.Recognizes,
    `Concise.NativeIncidenceDiagram.Runs,
    `Concise.NativeIncidenceDiagram.ArithmeticLaws,
    `Concise.NativeIncidenceDiagram.MetricLaws,
    `Concise.NativeIncidenceDiagram.PointLaws,
    `Concise.NativeIncidenceDiagram.Foundations,
    `Concise.NativeIncidenceDiagram.Returns,
    `Concise.NativeIncidenceDiagram.Translate,
    `Concise.NativeIncidenceDiagram.PolarOperators,
    `Concise.NativeIncidenceDiagram.Mirror,
    `Concise.NativeIncidenceDiagram.PolarGroup]
  let forbidden := ["Concise.NativeCauchy","Concise.NativeGaussianRational",
    "Concise.NativeCompleted","Concise.NativeSelection.","Concise.NativeRelationSelection.",
    "Concise.NativeIncidencePlane.ChartMap","Concise.NativeIncidenceDiagram.Realizable",
    "Concise.NativeIncidenceDiagram.AxisData","Concise.NativeIncidenceDiagram.AxisLimits",
    "Concise.NativeIncidenceDiagram.Named","Concise.NativeIncidenceDiagram.GaussianCode.value",
    "Concise.NativeIncidenceDiagram.GaussianTerm.Value","Concise.NativeIncidenceDiagram.Written",
    "Rat.", "Classical.choice", "Quot.sound", "propext"]
  let mut language : Array Json := #[]
  for n in pureNames do
    unless (env.checked.get.find? n).isSome do throwError "Missing language target {n}"
    let axes ← collectAxioms n
    unless axes.isEmpty do throwError "Axioms in the statement language {n}: {axes}"
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    let mut used : Array Name := #[]
    for d in deps.visited.toList do
      if forbidden.any (fun f => d.toString.startsWith f) || d == `Rat then
        throwError "Model dependency {d} in {n}"
      if d.toString.startsWith "Concise." then used := used.push d
    language := language.push <| Json.mkObj [("name",toJson n.toString),
      ("dependencies",toJson ((used.qsort Name.lt).map Name.toString))]
  let mut statements : Array Json := #[]
  for n in [
    `Concise.NativeIncidenceDiagram.self_return,
    `Concise.NativeIncidenceDiagram.recognition_solution,
    `Concise.NativeIncidenceDiagram.return_iff,
    `Concise.NativeIncidenceDiagram.Runs.later,
    `Concise.NativeIncidenceDiagram.Runs.unique] do
    let some info := env.checked.get.find? n | throwError "Missing {n}"
    let roots := info.type.getUsedConstants
    for r in roots do
      let (_, deps) := ((CollectAxioms.collect r).run env).run {}
      let axes ← collectAxioms r
      unless axes.isEmpty do throwError "Axioms through {r} in statement {n}: {axes}"
      for d in deps.visited.toList do
        if forbidden.any (fun f => d.toString.startsWith f) || d == `Rat then
          throwError "Model dependency {d} via {r} in the type of {n}"
    statements := statements.push <| Json.mkObj [("name",toJson n.toString),
      ("type_constants",toJson ((roots.qsort Name.lt).map Name.toString))]
  let blocked : List Name := [
    `Concise.NativeRelationSelection.dimension, `Concise.NativeRelationSelection.accepts_iff,
    `Concise.NativeRelationSelection.repeats_iff, `Concise.NativeRelationSelection.stable_iff,
    `Concise.NativeRelationSelection.four_families, `Concise.NativeRelationSelection.history,
    `Concise.NativeSelection.dimension_of_selected, `Concise.NativeSelection.dimension_of_return,
    `Concise.NativeSelection.joint_iff_two, `Concise.NativeIncidence.single_probe,
    `Concise.NativeReturnObservations.first_dimension, `Concise.NativeReturnObservations.loop_iff,
    `Concise.NativeFamilySelection.selects, `Concise.NativeFourFamilySearch.only_complex,
    `Concise.NativeFourFamilySearch.normalized_selection,
    `Concise.NativeIncidenceClaims.exactly_seven, `Concise.NativeIncidenceClaims.seven,
    `Concise.NativeGeometricClaims.only_realized, `Concise.NativeJointConsistency.unique,
    `Concise.NativeIncidenceCalculus.classification, `Concise.NativeArchiveSearch.selection,
    `Concise.NativeIncidenceClaims.forced_inputs, `Concise.NativeClaimRecovery.geometric_iff]
  for n in blocked do
    unless (env.checked.get.find? n).isSome do throwError "Missing audit target {n}"
  let geometric : List Name := [
    `Concise.NativeIncidenceDiagram.saturated,
    `Concise.NativeIncidenceDiagram.polar_cover,
    `Concise.NativeIncidenceDiagram.AxisData.lower,
    `Concise.NativeIncidenceDiagram.AxisData.reconstruct,
    `Concise.NativeIncidenceDiagram.polar_four_directions,
    `Concise.NativeIncidenceDiagram.gaussian_gap,
    `Concise.NativeIncidenceDiagram.AxisLimits.agree,
    `Concise.NativeIncidenceDiagram.AxisLimits.chart,
    `Concise.NativeIncidenceDiagram.chart_limits,
    `Concise.NativeIncidenceDiagram.limits_iff,
    `Concise.NativeIncidenceDiagram.compatible_iff,
    `Concise.NativeIncidenceDiagram.recognizes_iff,
    `Concise.NativeIncidenceDiagram.ScalarSymmetry.rigid,
    `Concise.NativeIncidenceDiagram.two_orientations,
    `Concise.NativeIncidenceDiagram.polar_arithmetic,
    `Concise.NativeIncidenceDiagram.polar_operators,
    `Concise.NativeIncidenceDiagram.recognition_solution,
    `Concise.NativeIncidenceDiagram.return_dimension,
    `Concise.NativeIncidenceDiagram.mixed_witness,
    `Concise.NativeIncidenceDiagram.Runs.later,
    `Concise.NativeIncidenceDiagram.polar_metric,
    `Concise.NativeIncidenceDiagram.self_return]
  let extraBlocked : List Name := [
    `Concise.NativeSelection.profile,
    `Concise.NativeSelection.kernel,
    `Concise.NativeIncidencePlane.KernelGraph,
    `Concise.NativeJointSigned.selected,
    `Concise.NativeIncidenceClaims.valid,
    `Concise.NativeClosureProof.raw_least,
    `Concise.NativeReturnObservations.power_zero,
    `Concise.NativeIncidenceDiagram.signed_iff]
  for n in extraBlocked do
    unless (env.checked.get.find? n).isSome do throwError "Missing audit target {n}"
  let roots : List Name := [
    `Concise.NativeIncidenceDiagram.saturated,
    `Concise.NativeIncidenceDiagram.polar_cover,
    `Concise.NativeIncidenceDiagram.AxisData.lower,
    `Concise.NativeIncidenceDiagram.AxisData.reconstruct,
    `Concise.NativeIncidenceDiagram.polar_four_directions,
    `Concise.NativeIncidenceDiagram.gaussian_gap,
    `Concise.NativeIncidenceDiagram.AxisLimits.agree,
    `Concise.NativeIncidenceDiagram.AxisLimits.chart,
    `Concise.NativeIncidenceDiagram.chart_limits,
    `Concise.NativeIncidenceDiagram.limits_iff,
    `Concise.NativeIncidenceDiagram.compatible_iff,
    `Concise.NativeIncidenceDiagram.recognizes_iff,
    `Concise.NativeIncidenceDiagram.ScalarSymmetry.rigid,
    `Concise.NativeIncidenceDiagram.two_orientations,
    `Concise.NativeIncidenceDiagram.polar_arithmetic,
    `Concise.NativeIncidenceDiagram.polar_operators,
    `Concise.NativeIncidenceDiagram.recognition_solution,
    `Concise.NativeIncidenceDiagram.return_dimension,
    `Concise.NativeIncidenceDiagram.mixed_witness,
    `Concise.NativeIncidenceDiagram.Runs.later,
    `Concise.NativeIncidenceDiagram.polar_metric,
    `Concise.NativeIncidenceDiagram.self_return,
    `Concise.NativeIncidenceDiagram.polar_solution,
    `Concise.NativeIncidenceDiagram.family_return]
  let mut paths : Array Json := #[]
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    unless (env.checked.get.find? root).isSome do throwError "Missing proof {root}"
    for n in blocked do
      if deps.visited.contains n then throwError "Unexpected theorem {n} in {root}"
    if geometric.contains root then
      for n in extraBlocked do
        if deps.visited.contains n then throwError "Unexpected shortcut {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.self_return then
      for n in [
    `Concise.NativeIncidenceDiagram.recognition_solution,
    `Concise.NativeIncidenceDiagram.AxisLimits.agree,
    `Concise.NativeIncidenceDiagram.AxisLimits.chart,
    `Concise.NativeIncidenceDiagram.polar_cover,
    `Concise.NativeIncidenceDiagram.saturated,
    `Concise.NativeIncidenceDiagram.AxisData.lower,
    `Concise.NativeIncidenceDiagram.GeometricDrawings.invert,
    `Concise.NativeIncidenceDiagram.Runs.later,
    `Concise.NativeIncidenceDiagram.two_orientations,
    `Concise.NativeIncidenceDiagram.polar_operators,
    `Concise.NativeIncidenceDiagram.polar_arithmetic,
    `Concise.NativeIncidenceDiagram.polar_metric,
    `Concise.NativeIncidenceDiagram.blind_pair,
    `Concise.NativeIncidenceDiagram.ScalarSymmetry.rigid] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.polar_solution then
      for n in [`Concise.NativeIncidenceDiagram.Runs.returns,`Concise.NativeIncidenceDiagram.output_solution,`Concise.NativeIncidenceDiagram.recognizes_iff,
                `Concise.NativeIncidenceClaims.valid,`Concise.NativeClosureProof.raw_least] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    let cs := deps.visited.toList.filter (fun n => n.toString.startsWith "Concise.")
    paths := paths.push <| Json.mkObj [("root", toJson root.toString),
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
    unless axes.all (fun n => n == `propext || n == `Quot.sound || n == `Classical.choice) do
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
  let report := Json.mkObj [("status", toJson "passed"),
    ("geometric_roots", toJson (geometric.map Name.toString)),
    ("geometric_exclusions", toJson (extraBlocked.map Name.toString)),
    ("statement_checks", Json.arr statements),
    ("language_checks", Json.arr language),
    ("dependency_checks", Json.arr paths), ("excluded_theorems", toJson (blocked.map Name.toString)), ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("owned_modules", toJson (cohort.map Name.toString)),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-polar-reconstruction/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
