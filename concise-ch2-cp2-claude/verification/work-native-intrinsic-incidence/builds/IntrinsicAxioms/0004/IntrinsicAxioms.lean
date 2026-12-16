import NativeOutputSolution
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativeBlindRecovery,
    `NativeBookHistory,
    `NativeCarriedContents,
    `NativeDiagramArea,
    `NativeDiagramContact,
    `NativeDiagramEquations,
    `NativeDiagramInvariance,
    `NativeDiagramParallel,
    `NativeDiagramRanks,
    `NativeDiagramReflection,
    `NativeDiagramReport,
    `NativeDiagramTransport,
    `NativeFrameCoordinates,
    `NativeFrameMotion,
    `NativeFrameRecovery,
    `NativeIncidenceDiagram,
    `NativeIncidenceVolume,
    `NativeInputDiagram,
    `NativeIntrinsicSolution,
    `NativeJointRecovery,
    `NativeKernelLanguage,
    `NativeKernelRecovery,
    `NativeNegativeRecovery,
    `NativeOperationTransport,
    `NativeOutputSolution,
    `NativePlaneLanguage,
    `NativePointBook,
    `NativePointDynamics,
    `NativePointEmbedding,
    `NativePointNumeral,
    `NativePointOrbit,
    `NativePointState,
    `NativeProjectiveArea,
    `NativeRealizedRotation,
    `NativeReportControls,
    `NativeScalarSymmetry,
    `NativeShearTangent,
    `NativeSingleAmbiguity,
    `NativeUnmarkedBootstrap,
    `NativeUnmarkedReport,
    `NativeUnmarkedSelection,
    `NativeVolumeTransport]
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
    let pureModules : List Name := [
    `NativeIncidenceDiagram,
    `NativePlaneLanguage,
    `NativeDiagramTransport,
    `NativeDiagramInvariance,
    `NativeOperationTransport,
    `NativeVolumeTransport,
    `NativePointDynamics,
    `NativePointNumeral,
    `NativeUnmarkedReport,
    `NativeDiagramReport,
    `NativeKernelLanguage]
    let purePredicates : List Name := [
    `Concise.NativeIncidenceDiagram.PointState,
    `Concise.NativeIncidenceDiagram.Step,
    `Concise.NativeIncidenceDiagram.Rotation,
    `Concise.NativeIncidenceDiagram.Readout,
    `Concise.NativeIncidenceDiagram.Volume,
    `Concise.NativeIncidenceDiagram.SignedVolume,
    `Concise.NativeIncidenceDiagram.Scale,
    `Concise.NativeIncidenceDiagram.Area,
    `Concise.NativeIncidenceDiagram.Shift,
    `Concise.NativeIncidenceDiagram.Stretch,
    `Concise.NativeIncidenceDiagram.NegativeIncidence,
    `Concise.NativeIncidenceDiagram.Negative,
    `Concise.NativeIncidenceDiagram.Incidence,
    `Concise.NativeIncidenceDiagram.Partner,
    `Concise.NativeIncidenceDiagram.Rebuild,
    `Concise.NativeIncidenceDiagram.RebuildTurn,
    `Concise.NativeIncidenceDiagram.Consistent]
    if (pureModules.contains env.header.moduleNames[idx]! || purePredicates.contains name) &&
        !axes.isEmpty then throwError "Incidence language used axioms at {name}: {axes}"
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
    `Concise.NativeIncidenceDiagram.history_unique,
    `Concise.NativeIncidenceDiagram.history_readout,
    `Concise.NativeIncidenceDiagram.recover_pair,
    `Concise.NativeIncidenceDiagram.blind_pair,
    `Concise.NativeIncidenceDiagram.returned_at,
    `Concise.NativeIncidenceDiagram.rotation_of_frame,
    `Concise.NativeIncidenceDiagram.readout_of_frame,
    `Concise.NativeIncidenceDiagram.Relabel.semilinear,
    `Concise.NativeIncidenceDiagram.ScalarSymmetry.realize,
    `Concise.NativeIncidenceDiagram.realization,
    `Concise.NativeIncidenceDiagram.unmarked,
    `Concise.NativeIncidenceDiagram.volume_iff,
    `Concise.NativeShear.volume_unique,
    `Concise.NativeShear.signed_tangent,
    `Concise.NativeIncidenceDiagram.joint_recovery,
    `Concise.NativeIncidenceDiagram.Fits.unique,
    `Concise.NativeIncidenceDiagram.observed_pair]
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
  let roots : List Name := geometric ++ [
    `Concise.NativeIncidenceDiagram.selection,
    `Concise.NativeIncidenceDiagram.Book.history,
    `Concise.NativeIncidenceDiagram.bootstrap,
    `Concise.NativeIncidenceDiagram.equations_iff,
    `Concise.NativeIncidenceDiagram.ReportControls.minimal,
    `Concise.NativeIncidenceDiagram.returns_step,
    `Concise.NativeIncidenceDiagram.output_solution,
    `Concise.NativeIncidenceDiagram.Solves.unique,
    `Concise.NativeIncidenceDiagram.single_ambiguity]
  let mut paths : Array Json := #[]
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    unless (env.checked.get.find? root).isSome do throwError "Missing proof {root}"
    for n in blocked do
      if deps.visited.contains n then throwError "Unexpected theorem {n} in {root}"
    if geometric.contains root then
      for n in extraBlocked do
        if deps.visited.contains n then throwError "Unexpected shortcut {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.selection then
      for n in [`Concise.NativeIncidenceDiagram.plane_of_report, `Concise.NativeIncidenceDiagram.box_iff, `Concise.NativeIncidenceDiagram.fork_iff,
                `Concise.NativeProbeMembership.reduce_from_stored] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.Book.history then
      for n in [`Concise.NativeClosureProof.raw_least, `Concise.NativeIncidenceClaims.valid,
                `Concise.NativeIncidenceDiagram.Book.prepare, `Concise.NativeIncidenceDiagram.Book.all_claims] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.bootstrap then
      for n in [`Concise.NativeIncidenceDiagram.returned_at, `Concise.NativeIncidenceDiagram.Book.history, `Concise.NativeIncidenceDiagram.size_of_shape] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.output_solution then
      for n in [`Concise.NativeIncidenceDiagram.joint_recovery, `Concise.NativeIncidenceDiagram.Solves.unique, `Concise.NativeIncidenceDiagram.Book.history,
                `Concise.NativeIncidenceDiagram.blind_pair, `Concise.NativeIncidenceDiagram.size_of_shape, `Concise.NativeIncidenceDiagram.history_unique] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    let cs := deps.visited.toList.filter (fun n => n.toString.startsWith "Concise.")
    paths := paths.push <| Json.mkObj [("root", toJson root.toString),
      ("project_dependencies", toJson ((cs.toArray.qsort Name.lt).map Name.toString))]
  let report := Json.mkObj [("status", toJson "passed"),
    ("geometric_roots", toJson (geometric.map Name.toString)),
    ("geometric_exclusions", toJson (extraBlocked.map Name.toString)),
    ("dependency_checks", Json.arr paths), ("excluded_theorems", toJson (blocked.map Name.toString)), ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("owned_modules", toJson (cohort.map Name.toString)),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-intrinsic-incidence/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
