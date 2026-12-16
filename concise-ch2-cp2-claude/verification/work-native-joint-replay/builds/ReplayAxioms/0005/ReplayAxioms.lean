import NativeReplaySolution
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativeReplayAgreement,
    `NativeReplayAlternatives,
    `NativeReplayApart,
    `NativeReplayBothBooks,
    `NativeReplayClosure,
    `NativeReplayCompare,
    `NativeReplayCompletion,
    `NativeReplayConstructive,
    `NativeReplayConstructiveGround,
    `NativeReplayConstructiveShift,
    `NativeReplayEval,
    `NativeReplayEvalTests,
    `NativeReplayFinite,
    `NativeReplayFiniteRecovery,
    `NativeReplayFixed,
    `NativeReplayGround,
    `NativeReplayHistory,
    `NativeReplayInteger,
    `NativeReplayIntegerNear,
    `NativeReplayIntegerTerms,
    `NativeReplayMeaning,
    `NativeReplayOmissions,
    `NativeReplayOutput,
    `NativeReplayOutputAxis,
    `NativeReplayOutputControl,
    `NativeReplayOutputLanguage,
    `NativeReplayOutputSlides,
    `NativeReplayOutputTriangle,
    `NativeReplayPencil,
    `NativeReplayPencilIntercepts,
    `NativeReplayPencilRecovery,
    `NativeReplayPointCycle,
    `NativeReplayPointGround,
    `NativeReplayPointRun,
    `NativeReplayPointTests,
    `NativeReplayProgram,
    `NativeReplayPure,
    `NativeReplayPureBoundary,
    `NativeReplayQueries,
    `NativeReplayRange,
    `NativeReplayRapid,
    `NativeReplaySecants,
    `NativeReplaySelection,
    `NativeReplaySeparation,
    `NativeReplaySolution,
    `NativeReplaySpan,
    `NativeReplaySteps,
    `NativeReplayStorage,
    `NativeReplayStorageWire,
    `NativeReplayStores,
    `NativeReplayValidity]
  for n in cohort do
    unless env.header.moduleNames.contains n do throwError "Missing import {n}"
  let pureNames : List Name := [
    `Concise.NativeIncidenceDiagram.LeanPencils,
    `Concise.NativeIncidenceDiagram.LeanDrawings,
    `Concise.NativeIncidenceDiagram.UnitSteps,
    `Concise.NativeIncidenceDiagram.LiteralStep,
    `Concise.NativeIncidenceDiagram.StepProduct,
    `Concise.NativeIncidenceDiagram.StepSum,
    `Concise.NativeIncidenceDiagram.IntegerReading,
    `Concise.NativeIncidenceDiagram.PointLT,
    `Concise.NativeIncidenceDiagram.PointLE,
    `Concise.NativeIncidenceDiagram.PointNatLE,
    `Concise.NativeIncidenceDiagram.IntegerTerm.Draw,
    `Concise.NativeIncidenceDiagram.IntegerTerm.Equal,
    `Concise.NativeIncidenceDiagram.IntegerTerm.Less,
    `Concise.NativeIncidenceDiagram.PointEval,
    `Concise.NativeIncidenceDiagram.PointNear,
    `Concise.NativeIncidenceDiagram.PointTends,
    `Concise.NativeIncidenceDiagram.PointTests,
    `Concise.NativeIncidenceDiagram.PointGround,
    `Concise.NativeIncidenceDiagram.SecantReadout,
    `Concise.NativeIncidenceDiagram.Secants,
    `Concise.NativeIncidenceDiagram.PointPair,
    `Concise.NativeIncidenceDiagram.ChordStep,
    `Concise.NativeIncidenceDiagram.PointRun,
    `Concise.NativeIncidenceDiagram.PointFoundations,
    `Concise.NativeIncidenceDiagram.PointCycle,
    `Concise.NativeIncidenceDiagram.Journal.Equation]
  let forbidden := ["Concise.NativeCauchy","Concise.NativeGaussianRational",
    "Concise.NativeCompleted","Concise.NativeSelection.","Concise.NativeRelationSelection.",
    "Concise.NativeIncidencePlane.ChartMap","Concise.NativeIncidenceDiagram.Realizable",
    "Concise.NativeIncidenceDiagram.AxisData","Concise.NativeIncidenceDiagram.AxisLimits",
    "Concise.NativeIncidenceDiagram.Named","Concise.NativeIncidenceDiagram.GaussianCode.value",
    "Concise.NativeIncidenceDiagram.GaussianTerm.Value","Concise.NativeIncidenceDiagram.Written",
    "Concise.NativeIncidenceDiagram.GaussianCode.Eval","Concise.NativeIncidenceDiagram.GaussianCode.Near",
    "Concise.NativeIncidenceDiagram.GaussianCode.Positive","Concise.NativeIncidenceDiagram.IntegerTerm.value",
    "Concise.NativeIncidenceDiagram.Calibrates","Concise.NativeIncidenceDiagram.SignedVolume",
    "Concise.NativeIncidenceDiagram.Recognizes","Concise.NativeIncidenceDiagram.RapidTests",
    "Concise.NativeIncidenceDiagram.Chart","Concise.NativeIncidenceClaims.theory",
    "Concise.NativeDirectUpdate.Fixed","Concise.NativeIncidenceDiagram.Journal.meaning",
    "Rat.", "Classical.choice", "Quot.sound", "propext"]
  let axiomFree : List Name := [
    `Concise.NativeIncidenceDiagram.PointTests.apart,
    `Concise.NativeIncidenceDiagram.UnitSteps.steps,
    `Concise.NativeIncidenceDiagram.PointGround.integers,
    `Concise.NativeIncidenceDiagram.IntegerSteps.code_arithmetic,
    `Concise.NativeIncidenceDiagram.PointGround.code_arithmetic,
    `Concise.NativeIncidenceDiagram.IntegerSteps.term_equal,
    `Concise.NativeIncidenceDiagram.IntegerSteps.term_less,
    `Concise.NativeIncidenceDiagram.IntegerSteps.step_sum,
    `Concise.NativeIncidenceDiagram.IntegerSteps.step_product,
    `Concise.NativeIncidenceDiagram.IntegerSteps.evaluate,
    `Concise.NativeIncidenceDiagram.IntegerSteps.distinct,
    `Concise.NativeIncidenceDiagram.IntegerSteps.index_order,
    `Concise.NativeIncidenceDiagram.Journal.Pure.nonempty_iff,
    `Concise.NativeIncidenceDiagram.Journal.Pure.unique_nonempty,
    `Concise.NativeIncidenceDiagram.Journal.Pure.equation_iff,
    `Concise.NativeIncidenceDiagram.Journal.Pure.split_iff_em,
    `Concise.NativeIncidenceDiagram.Journal.Pure.active_equation,
    `Concise.NativeIncidenceDiagram.Journal.Pure.active_nonempty,
    `Concise.NativeIncidenceDiagram.PointGround.to_ground,
    `Concise.NativeIncidenceDiagram.PointPair.to_chords,
    `Concise.NativeIncidenceDiagram.CodeAgreement.drawing_tests]
  for n in axiomFree do
    unless (env.checked.get.find? n).isSome do throwError "Missing constructive target {n}"
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "Unexpected axiom dependency in {n}: {ax}"
  let numerical := [`Int.add,`Int.mul,`Int.neg,`Int.sub,`Int.le,`Int.lt,`Nat.mul,`Nat.add,`Nat.sub,`Nat.pow,`Nat.lt,`Nat.le]
  for n in numerical do
    unless (env.checked.get.find? n).isSome do throwError "Missing numerical symbol {n}"
  let basic : List Name := [
    `Concise.NativeIncidenceDiagram.PointGround,
    `Concise.NativeIncidenceDiagram.PointPair,
    `Concise.NativeIncidenceDiagram.PointTests,
    `Concise.NativeIncidenceDiagram.SecantReadout,
    `Concise.NativeIncidenceDiagram.ChordStep]
  for n in basic do
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    for a in numerical do
      if deps.visited.contains a then throwError "External numerical operation {a} in {n}"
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
    `Concise.NativeIncidenceDiagram.point_return,
    `Concise.NativeIncidenceDiagram.point_witness,
    `Concise.NativeIncidenceDiagram.point_solution,
    `Concise.NativeIncidenceDiagram.PointRun.unique,
    `Concise.NativeIncidenceDiagram.PointRun.later,
    `Concise.NativeIncidenceDiagram.PointRun.cycle,
    `Concise.NativeIncidenceDiagram.Journal.Pure.nonempty_iff,
    `Concise.NativeIncidenceDiagram.Journal.Pure.unique_nonempty,
    `Concise.NativeIncidenceDiagram.Journal.Pure.equation_iff,
    `Concise.NativeIncidenceDiagram.Journal.Pure.split_iff_em] do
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
    `Concise.NativeIncidenceDiagram.Ground.chart,
    `Concise.NativeIncidenceDiagram.RapidTests.separates,
    `Concise.NativeIncidenceDiagram.RapidTests.finishes,
    `Concise.NativeIncidenceDiagram.RapidTests.coherent,
    `Concise.NativeIncidenceDiagram.HasPartialAxis.dense,
    `Concise.NativeIncidenceDiagram.LeanDrawings.positive,
    `Concise.NativeIncidenceDiagram.LeanDrawings.square,
    `Concise.NativeIncidenceDiagram.LeanPencils.zeroSum,
    `Concise.NativeIncidenceDiagram.PointTests.apart,
    `Concise.NativeIncidenceDiagram.IntegerSteps.code_arithmetic,
    `Concise.NativeIncidenceDiagram.PointGround.code_arithmetic,
    `Concise.NativeIncidenceDiagram.secant_pole_control,
    `Concise.NativeIncidenceDiagram.secant_readout_iff,
    `Concise.NativeIncidenceDiagram.PointGround.ground,
    `Concise.NativeIncidenceDiagram.Ground.point,
    `Concise.NativeIncidenceDiagram.point_ground_iff,
    `Concise.NativeIncidenceDiagram.point_pair_iff,
    `Concise.NativeIncidenceDiagram.PointRun.runs,
    `Concise.NativeIncidenceDiagram.PointRun.unique,
    `Concise.NativeIncidenceDiagram.point_solution,
    `Concise.NativeIncidenceDiagram.point_witness,
    `Concise.NativeIncidenceDiagram.Journal.Pure.nonempty_iff,
    `Concise.NativeIncidenceDiagram.Journal.Pure.split_iff_em,
    `Concise.NativeIncidenceDiagram.Journal.Pure.unique_nonempty,
    `Concise.NativeIncidenceDiagram.Journal.sound_rules,
    `Concise.NativeIncidenceDiagram.Journal.recoverable_iff,
    `Concise.NativeIncidenceDiagram.Journal.support_iff,
    `Concise.NativeIncidenceDiagram.Journal.point_dimension,
    `Concise.NativeIncidenceDiagram.Journal.full_proof_iff,
    `Concise.NativeIncidenceDiagram.PointGround.to_ground,
    `Concise.NativeIncidenceDiagram.PointPair.to_chords,
    `Concise.NativeIncidenceDiagram.volume_secant,
    `Concise.NativeIncidenceDiagram.secant_coordinates,
    `Concise.NativeIncidenceDiagram.Journal.alternatives,
    `Concise.NativeIncidenceDiagram.Journal.Records.returns]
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
    `Concise.NativeIncidenceDiagram.Ground.chart,
    `Concise.NativeIncidenceDiagram.RapidTests.separates,
    `Concise.NativeIncidenceDiagram.RapidTests.finishes,
    `Concise.NativeIncidenceDiagram.RapidTests.coherent,
    `Concise.NativeIncidenceDiagram.HasPartialAxis.dense,
    `Concise.NativeIncidenceDiagram.LeanDrawings.positive,
    `Concise.NativeIncidenceDiagram.LeanDrawings.square,
    `Concise.NativeIncidenceDiagram.LeanPencils.zeroSum,
    `Concise.NativeIncidenceDiagram.PointTests.apart,
    `Concise.NativeIncidenceDiagram.IntegerSteps.code_arithmetic,
    `Concise.NativeIncidenceDiagram.PointGround.code_arithmetic,
    `Concise.NativeIncidenceDiagram.secant_pole_control,
    `Concise.NativeIncidenceDiagram.secant_readout_iff,
    `Concise.NativeIncidenceDiagram.PointGround.ground,
    `Concise.NativeIncidenceDiagram.Ground.point,
    `Concise.NativeIncidenceDiagram.point_ground_iff,
    `Concise.NativeIncidenceDiagram.point_pair_iff,
    `Concise.NativeIncidenceDiagram.PointRun.runs,
    `Concise.NativeIncidenceDiagram.PointRun.unique,
    `Concise.NativeIncidenceDiagram.point_solution,
    `Concise.NativeIncidenceDiagram.point_witness,
    `Concise.NativeIncidenceDiagram.Journal.Pure.nonempty_iff,
    `Concise.NativeIncidenceDiagram.Journal.Pure.split_iff_em,
    `Concise.NativeIncidenceDiagram.Journal.Pure.unique_nonempty,
    `Concise.NativeIncidenceDiagram.Journal.sound_rules,
    `Concise.NativeIncidenceDiagram.Journal.recoverable_iff,
    `Concise.NativeIncidenceDiagram.Journal.support_iff,
    `Concise.NativeIncidenceDiagram.Journal.point_dimension,
    `Concise.NativeIncidenceDiagram.Journal.full_proof_iff,
    `Concise.NativeIncidenceDiagram.PointGround.to_ground,
    `Concise.NativeIncidenceDiagram.PointPair.to_chords,
    `Concise.NativeIncidenceDiagram.volume_secant,
    `Concise.NativeIncidenceDiagram.secant_coordinates,
    `Concise.NativeIncidenceDiagram.Journal.alternatives,
    `Concise.NativeIncidenceDiagram.Journal.Records.returns,
    `Concise.NativeIncidenceDiagram.Journal.journal_solution,
    `Concise.NativeIncidenceDiagram.Journal.supporting_solution,
    `Concise.NativeIncidenceDiagram.Journal.realized_pair]
  let mut paths : Array Json := #[]
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    unless (env.checked.get.find? root).isSome do throwError "Missing proof {root}"
    for n in blocked do
      if deps.visited.contains n then throwError "Unexpected theorem {n} in {root}"
    if geometric.contains root then
      for n in extraBlocked do
        if deps.visited.contains n then throwError "Unexpected shortcut {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.point_solution then
      for n in [
    `Concise.NativeIncidenceDiagram.point_pair_iff,
    `Concise.NativeIncidenceDiagram.PointRun.runs,
    `Concise.NativeIncidenceDiagram.RapidTests.separates,
    `Concise.NativeIncidenceDiagram.RapidTests.lift_subsequence,
    `Concise.NativeIncidenceDiagram.Finishes.agree,
    `Concise.NativeIncidenceDiagram.PartialAxis.partner,
    `Concise.NativeIncidenceDiagram.LeanPencils.zeroSum,
    `Concise.NativeIncidenceDiagram.LeanDrawings.positive,
    `Concise.NativeIncidenceDiagram.LeanDrawings.square,
    `Concise.NativeIncidenceDiagram.PointTests.apart,
    `Concise.NativeIncidenceDiagram.secant_readout_iff,
    `Concise.NativeIncidenceDiagram.volume_secant,
    `Concise.NativeIncidenceDiagram.secant_triangle_iff,
    `Concise.NativeIncidenceDiagram.Ground.chart] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.Journal.Records.returns then
      for n in [
    `Concise.NativeIncidenceDiagram.Replay.numeral_separates,
    `Concise.NativeIncidenceDiagram.Journal.Realized.foundations,
    `Concise.NativeIncidenceDiagram.Journal.sound_rules] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.Journal.realized_pair then
      for n in [
    `Concise.NativeIncidenceDiagram.Journal.journal_solution,
    `Concise.NativeIncidenceDiagram.Journal.sound_rules,
    `Concise.NativeIncidenceDiagram.PointPair.to_chords,
    `Concise.NativeIncidenceDiagram.Journal.Pure.unique_nonempty,
    `Concise.NativeIncidenceDiagram.Journal.Carries.reproduces,
    `Concise.NativeIncidenceDiagram.PointGround.code_arithmetic,
    `Concise.NativeIncidenceDiagram.Journal.Stores.both,
    `Concise.NativeIncidenceDiagram.Journal.Filed.recover,
    `Concise.NativeIncidenceDiagram.Journal.Realized.foundations,
    `Concise.NativeIncidenceDiagram.Replay.Checked.replay,
    `Concise.NativeIncidenceDiagram.polar_solution] do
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
    ("constructive", toJson (axiomFree.map Name.toString)),
    ("arithmetic_exclusions",toJson (numerical.map Name.toString)),
    ("point_criteria",toJson (basic.map Name.toString)),
    ("geometric_roots", toJson (geometric.map Name.toString)),
    ("geometric_exclusions", toJson (extraBlocked.map Name.toString)),
    ("statement_checks", Json.arr statements),
    ("language_checks", Json.arr language),
    ("dependency_checks", Json.arr paths), ("excluded_theorems", toJson (blocked.map Name.toString)), ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("owned_modules", toJson (cohort.map Name.toString)),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-replay/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
