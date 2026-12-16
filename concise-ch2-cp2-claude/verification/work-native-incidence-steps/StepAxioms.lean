import NativeStepSolution
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativeStepChart,
    `NativeStepCoupling,
    `NativeStepDeletion,
    `NativeStepGround,
    `NativeStepJoint,
    `NativeStepLedger,
    `NativeStepLimit,
    `NativeStepLimitPairs,
    `NativeStepMark,
    `NativeStepMeaning,
    `NativeStepPole,
    `NativeStepPoleControl,
    `NativeStepPoleRecovery,
    `NativeStepPoleSlides,
    `NativeStepRay,
    `NativeStepReadback,
    `NativeStepReflection,
    `NativeStepRigidity,
    `NativeStepSolution,
    `NativeStepSparse,
    `NativeStepStorage,
    `NativeStepSupport,
    `NativeStepTransfer,
    `NativeStepUnits]
  for n in cohort do
    unless env.header.moduleNames.contains n do throwError "Missing import {n}"
  let pureNames : List Name := [
    `Concise.NativeIncidenceDiagram.Across,
    `Concise.NativeIncidenceDiagram.RayPair,
    `Concise.NativeIncidenceDiagram.Transversal,
    `Concise.NativeIncidenceDiagram.Rise,
    `Concise.NativeIncidenceDiagram.Shear,
    `Concise.NativeIncidenceDiagram.PencilMoves,
    `Concise.NativeIncidenceDiagram.Reflection,
    `Concise.NativeIncidenceDiagram.Projection,
    `Concise.NativeIncidenceDiagram.Rays,
    `Concise.NativeIncidenceDiagram.SparseTests,
    `Concise.NativeIncidenceDiagram.PairCluster,
    `Concise.NativeIncidenceDiagram.ClusterTests,
    `Concise.NativeIncidenceDiagram.MotionGround,
    `Concise.NativeIncidenceDiagram.MotionPair,
    `Concise.NativeIncidenceDiagram.OpenChords,
    `Concise.NativeIncidenceDiagram.OpenReadout,
    `Concise.NativeIncidenceDiagram.JointSecants,
    `Concise.NativeIncidenceDiagram.AxialSlides,
    `Concise.NativeIncidenceDiagram.SharedEdge,
    `Concise.NativeIncidenceDiagram.TransferBook.RadialSymmetry,
    `Concise.NativeIncidenceDiagram.TransferBook.GridTests,
    `Concise.NativeIncidenceDiagram.TransferBook.Observes,
    `Concise.NativeIncidenceDiagram.TransferBook.Witnesses,
    `Concise.NativeIncidenceDiagram.TransferBook.Equation,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked,
    `Concise.NativeIncidenceDiagram.TransferBook.Full]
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
    "Concise.NativeIncidenceDiagram.TransferBook.meaning", "Concise.NativeIncidenceDiagram.PointGround",
    "Concise.NativeIncidenceDiagram.LeanDrawings", "Concise.NativeIncidenceDiagram.UnitSteps",
    "Rat.", "Classical.choice", "Quot.sound", "propext"]
  let axiomFree : List Name := [
    `Concise.NativeIncidenceDiagram.PencilMoves.integer_language,
    `Concise.NativeIncidenceDiagram.PencilMoves.single,
    `Concise.NativeIncidenceDiagram.PencilMoves.solve,
    `Concise.NativeIncidenceDiagram.PencilMoves.drawings,
    `Concise.NativeIncidenceDiagram.PencilMoves.transport,
    `Concise.NativeIncidenceDiagram.PencilMoves.units,
    `Concise.NativeIncidenceDiagram.PencilMoves.advance,
    `Concise.NativeIncidenceDiagram.PencilMoves.exchange,
    `Concise.NativeIncidenceDiagram.PencilMoves.shift_sum,
    `Concise.NativeIncidenceDiagram.PencilMoves.transport_ray,
    `Concise.NativeIncidenceDiagram.PencilMoves.full_rays,
    `Concise.NativeIncidenceDiagram.PencilMoves.mark_from_projection,
    `Concise.NativeIncidenceDiagram.PencilMoves.unit_from_reflection,
    `Concise.NativeIncidenceDiagram.Rays.single,
    `Concise.NativeIncidenceDiagram.Rays.drawings,
    `Concise.NativeIncidenceDiagram.Reflection.graph,
    `Concise.NativeIncidenceDiagram.Reflection.functional,
    `Concise.NativeIncidenceDiagram.Reflection.drawings,
    `Concise.NativeIncidenceDiagram.SparseTests.apart,
    `Concise.NativeIncidenceDiagram.SparseTests.integers,
    `Concise.NativeIncidenceDiagram.SparseTests.separate,
    `Concise.NativeIncidenceDiagram.TransferBook.equation_iff,
    `Concise.NativeIncidenceDiagram.TransferBook.nonempty_iff,
    `Concise.NativeIncidenceDiagram.TransferBook.unique_nonempty,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.forces_dimension,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.exact,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.unique,
    `Concise.NativeIncidenceDiagram.TransferBook.empty_control,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.recovery,
    `Concise.NativeIncidenceDiagram.TransferBook.entails_deletion,
    `Concise.NativeIncidenceDiagram.TransferBook.recoverable_support,
    `Concise.NativeIncidenceDiagram.TransferBook.support_recoverable,
    `Concise.NativeIncidenceDiagram.TransferBook.journal_no_self,
    `Concise.NativeIncidenceDiagram.TransferBook.recovery_iff,
    `Concise.NativeIncidenceDiagram.TransferBook.journal_recovery_iff]
  for n in axiomFree do
    unless (env.checked.get.find? n).isSome do throwError "Missing constructive target {n}"
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "Unexpected axiom dependency in {n}: {ax}"
  let numerical := [`Int.add,`Int.mul,`Int.neg,`Int.sub,`Int.le,`Int.lt,`Nat.mul,`Nat.add,`Nat.sub,`Nat.pow,`Nat.lt,`Nat.le]
  for n in numerical do
    unless (env.checked.get.find? n).isSome do throwError "Missing numerical symbol {n}"
  let basic : List Name := [
    `Concise.NativeIncidenceDiagram.MotionGround,
    `Concise.NativeIncidenceDiagram.MotionPair,
    `Concise.NativeIncidenceDiagram.PencilMoves,
    `Concise.NativeIncidenceDiagram.Reflection,
    `Concise.NativeIncidenceDiagram.SparseTests,
    `Concise.NativeIncidenceDiagram.Projection,
    `Concise.NativeIncidenceDiagram.JointSecants,
    `Concise.NativeIncidenceDiagram.TransferBook.Witnesses,
    `Concise.NativeIncidenceDiagram.TransferBook.Observes]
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
    `Concise.NativeIncidenceDiagram.TransferBook.equation_iff,
    `Concise.NativeIncidenceDiagram.TransferBook.nonempty_iff,
    `Concise.NativeIncidenceDiagram.TransferBook.unique_nonempty,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.forces_dimension,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.exact,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.unique,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.recovery,
    `Concise.NativeIncidenceDiagram.TransferBook.empty_control] do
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
    `Concise.NativeIncidenceDiagram.PencilMoves.integer_language,
    `Concise.NativeIncidenceDiagram.PencilMoves.units,
    `Concise.NativeIncidenceDiagram.MotionGround.chart,
    `Concise.NativeIncidenceDiagram.MotionGround.point,
    `Concise.NativeIncidenceDiagram.motion_chart,
    `Concise.NativeIncidenceDiagram.motion_iff,
    `Concise.NativeIncidenceDiagram.motion_pair_iff,
    `Concise.NativeIncidenceDiagram.joint_secants_iff,
    `Concise.NativeIncidenceDiagram.shared_edge_control,
    `Concise.NativeIncidenceDiagram.SparseTests.clusters,
    `Concise.NativeIncidenceDiagram.ClusterTests.finish,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.recovery,
    `Concise.NativeIncidenceDiagram.TransferBook.linked,
    `Concise.NativeIncidenceDiagram.TransferBook.joint_full,
    `Concise.NativeIncidenceDiagram.TransferBook.joint_chart,
    `Concise.NativeIncidenceDiagram.TransferBook.joint_unique,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.rigid,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.unique_pair,
    `Concise.NativeIncidenceDiagram.TransferBook.repairs_chart,
    `Concise.NativeIncidenceDiagram.TransferBook.return_point,
    `Concise.NativeIncidenceDiagram.TransferBook.sound_rules,
    `Concise.NativeIncidenceDiagram.TransferBook.Realized.read]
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
    `Concise.NativeIncidenceDiagram.PencilMoves.integer_language,
    `Concise.NativeIncidenceDiagram.PencilMoves.units,
    `Concise.NativeIncidenceDiagram.MotionGround.chart,
    `Concise.NativeIncidenceDiagram.MotionGround.point,
    `Concise.NativeIncidenceDiagram.motion_chart,
    `Concise.NativeIncidenceDiagram.motion_iff,
    `Concise.NativeIncidenceDiagram.motion_pair_iff,
    `Concise.NativeIncidenceDiagram.joint_secants_iff,
    `Concise.NativeIncidenceDiagram.shared_edge_control,
    `Concise.NativeIncidenceDiagram.SparseTests.clusters,
    `Concise.NativeIncidenceDiagram.ClusterTests.finish,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.recovery,
    `Concise.NativeIncidenceDiagram.TransferBook.linked,
    `Concise.NativeIncidenceDiagram.TransferBook.joint_full,
    `Concise.NativeIncidenceDiagram.TransferBook.joint_chart,
    `Concise.NativeIncidenceDiagram.TransferBook.joint_unique,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.rigid,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.unique_pair,
    `Concise.NativeIncidenceDiagram.TransferBook.repairs_chart,
    `Concise.NativeIncidenceDiagram.TransferBook.return_point,
    `Concise.NativeIncidenceDiagram.TransferBook.sound_rules,
    `Concise.NativeIncidenceDiagram.TransferBook.Realized.read,
    `Concise.NativeIncidenceDiagram.TransferBook.Stores.books,
    `Concise.NativeIncidenceDiagram.TransferBook.storage_iff,
    `Concise.NativeIncidenceDiagram.TransferBook.solution,
    `Concise.NativeIncidenceDiagram.TransferBook.Repairs.readouts,
    `Concise.NativeIncidenceDiagram.TransferBook.bootstrap]
  let mut paths : Array Json := #[]
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    unless (env.checked.get.find? root).isSome do throwError "Missing proof {root}"
    for n in blocked do
      if deps.visited.contains n then throwError "Unexpected theorem {n} in {root}"
    if geometric.contains root then
      for n in extraBlocked do
        if deps.visited.contains n then throwError "Unexpected shortcut {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.PencilMoves.integer_language then
      for n in [
    `Concise.NativeIncidenceDiagram.PencilMoves.full_rays,
    `Concise.NativeIncidenceDiagram.PencilMoves.advance,
    `Concise.NativeIncidenceDiagram.PencilMoves.shift_sum,
    `Concise.NativeIncidenceDiagram.PencilMoves.transport_ray,
    `Concise.NativeIncidenceDiagram.PencilMoves.units,
    `Concise.NativeIncidenceDiagram.PencilMoves.drawings,
    `Concise.NativeIncidenceDiagram.Reflection.drawings,
    `Concise.NativeIncidenceDiagram.SparseTests.apart,
    `Concise.NativeIncidenceDiagram.IntegerSteps.code_arithmetic] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.TransferBook.joint_full then
      for n in [
    `Concise.NativeIncidenceDiagram.TransferBook.linked,
    `Concise.NativeIncidenceDiagram.TransferBook.realized_symmetry,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.exact,
    `Concise.NativeIncidenceDiagram.TransferBook.Linked.forces_dimension,
    `Concise.NativeIncidenceDiagram.TransferBook.nonempty_iff,
    `Concise.NativeIncidenceDiagram.Journal.Pure.nonempty_iff] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.TransferBook.bootstrap then
      for n in [
    `Concise.NativeIncidenceDiagram.TransferBook.joint_full,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.intertwines,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.rigid,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.unique_pair,
    `Concise.NativeIncidenceDiagram.TransferBook.return_point,
    `Concise.NativeIncidenceDiagram.TransferBook.Stores.books,
    `Concise.NativeIncidenceDiagram.TransferBook.Stores.carries,
    `Concise.NativeIncidenceDiagram.TransferBook.Filed.replay,
    `Concise.NativeIncidenceDiagram.TransferBook.sound_rules,
    `Concise.NativeIncidenceDiagram.TransferBook.repairs_iff,
    `Concise.NativeIncidenceDiagram.Journal.sound_rules,
    `Concise.NativeIncidenceDiagram.Replay.Checked.replay,
    `Concise.NativeIncidenceDiagram.TransferBook.exists_joint,
    `Concise.NativeIncidenceDiagram.TransferBook.witnesses_iff,
    `Concise.NativeIncidenceDiagram.TransferBook.entails_deletion] do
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
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-incidence-steps/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
