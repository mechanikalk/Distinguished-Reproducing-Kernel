import NativeLocalSolution
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativeLocalCheck,
    `NativeLocalCheckAgreement,
    `NativeLocalClone,
    `NativeLocalCloneControl,
    `NativeLocalCloneMoves,
    `NativeLocalCloneReflection,
    `NativeLocalCloneTests,
    `NativeLocalDirect,
    `NativeLocalFactor,
    `NativeLocalFork,
    `NativeLocalIndependence,
    `NativeLocalInverse,
    `NativeLocalMeaning,
    `NativeLocalMetric,
    `NativeLocalQueries,
    `NativeLocalQuotient,
    `NativeLocalRay,
    `NativeLocalRayExact,
    `NativeLocalReadback,
    `NativeLocalRecovery,
    `NativeLocalRigidity,
    `NativeLocalRows,
    `NativeLocalSelection,
    `NativeLocalSingle,
    `NativeLocalSolution,
    `NativeLocalSpan,
    `NativeLocalStorage,
    `NativeLocalTable,
    `NativeLocalValues]
  for n in cohort do
    unless env.header.moduleNames.contains n do throwError "Missing import {n}"
  let pureNames : List Name := [
    `Concise.NativeIncidenceDiagram.LocalCheck.fetch,
    `Concise.NativeIncidenceDiagram.LocalCheck.present,
    `Concise.NativeIncidenceDiagram.LocalCheck.includes,
    `Concise.NativeIncidenceDiagram.LocalCheck.run,
    `Concise.NativeIncidenceDiagram.LocalCheck.check,
    `Concise.NativeIncidenceDiagram.LocalCheck.Single,
    `Concise.NativeIncidenceDiagram.LocalCheck.Supported,
    `Concise.NativeIncidenceDiagram.LocalCheck.Delete,
    `Concise.NativeIncidenceDiagram.RowSeparation,
    `Concise.NativeIncidenceDiagram.LocalData,
    `Concise.NativeIncidenceDiagram.LocalGround,
    `Concise.NativeIncidenceDiagram.Rows,
    `Concise.NativeIncidenceDiagram.row,
    `Concise.NativeIncidenceDiagram.RowRelation,
    `Concise.NativeIncidenceDiagram.MarkedRigidity,
    `Concise.NativeIncidenceDiagram.MarkedRowRigidity,
    `Concise.NativeIncidenceDiagram.LocalBook.rules,
    `Concise.NativeIncidenceDiagram.LocalBook.meaning,
    `Concise.NativeIncidenceDiagram.LocalBook.Equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Repairs,
    `Concise.NativeIncidenceDiagram.LocalBook.Restore,
    `Concise.NativeIncidenceDiagram.LocalBook.Three,
    `Concise.NativeIncidenceDiagram.LocalBook.ReturnPair,
    `Concise.NativeIncidenceDiagram.LocalBook.Covers]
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
    "Concise.NativeIncidenceDiagram.TransferBook.meaning", "Concise.NativeIncidenceDiagram.MarkedChart",
    "Concise.NativeIncidenceDiagram.TransferBook.Joint","Concise.NativeIncidenceDiagram.TransferBook.Linked",
    "Rat.", "Classical.choice", "Quot.sound", "propext"]
  let axiomFree : List Name := [
    `Concise.NativeIncidenceDiagram.LocalCheck.present_iff,
    `Concise.NativeIncidenceDiagram.LocalCheck.run_sound,
    `Concise.NativeIncidenceDiagram.LocalCheck.sound,
    `Concise.NativeIncidenceDiagram.LocalCheck.single,
    `Concise.NativeIncidenceDiagram.LocalCheck.delete_iff,
    `Concise.NativeIncidenceDiagram.LocalCheck.supported_of_single,
    `Concise.NativeIncidenceDiagram.LocalCheck.single_iff,
    `Concise.NativeIncidenceDiagram.PencilMoves.fork,
    `Concise.NativeIncidenceDiagram.PencilMoves.cancel_factor,
    `Concise.NativeIncidenceDiagram.PencilMoves.radial_neighbor,
    `Concise.NativeIncidenceDiagram.PencilMoves.divide,
    `Concise.NativeIncidenceDiagram.PencilMoves.product_exists,
    `Concise.NativeIncidenceDiagram.PencilMoves.right_inverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.axis_stable,
    `Concise.NativeIncidenceDiagram.PencilMoves.undo,
    `Concise.NativeIncidenceDiagram.PencilMoves.inverse_reverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.two_sided_inverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.point_labels,
    `Concise.NativeIncidenceDiagram.PencilMoves.norm_zero,
    `Concise.NativeIncidenceDiagram.PencilMoves.axis_anisotropy,
    `Concise.NativeIncidenceDiagram.PencilMoves.pairing_unique,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_unique,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_complement,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_iff,
    `Concise.NativeIncidenceDiagram.PencilMoves.quadrance_iff,
    `Concise.NativeIncidenceDiagram.PencilMoves.spread_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.proper,
    `Concise.NativeIncidenceDiagram.LocalBook.equation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.nonempty_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.unique_nonempty,
    `Concise.NativeIncidenceDiagram.LocalBook.local_proof_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.force_separation,
    `Concise.NativeIncidenceDiagram.LocalBook.equation_full,
    `Concise.NativeIncidenceDiagram.LocalBook.certified_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.repairs_full,
    `Concise.NativeIncidenceDiagram.LocalBook.repairs_equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Repairs.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Repairs.integer_language,
    `Concise.NativeIncidenceDiagram.LocalBook.Repairs.three,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.point,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.fork,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.measure,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.full,
    `Concise.NativeIncidenceDiagram.LocalBook.three_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.three_equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.certified,
    `Concise.NativeIncidenceDiagram.LocalBook.missing_fork,
    `Concise.NativeIncidenceDiagram.LocalBook.missing_exclusion]
  for n in axiomFree do
    unless (env.checked.get.find? n).isSome do throwError "Missing constructive target {n}"
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "Unexpected axiom dependency in {n}: {ax}"
  let numerical := [`Int.add,`Int.mul,`Int.neg,`Int.sub,`Int.le,`Int.lt,`Nat.mul,`Nat.add,`Nat.sub,`Nat.pow,`Nat.lt,`Nat.le]
  for n in numerical do
    unless (env.checked.get.find? n).isSome do throwError "Missing numerical symbol {n}"
  let basic : List Name := [
    `Concise.NativeIncidenceDiagram.LocalCheck.fetch,
    `Concise.NativeIncidenceDiagram.LocalCheck.present,
    `Concise.NativeIncidenceDiagram.LocalCheck.includes,
    `Concise.NativeIncidenceDiagram.LocalCheck.run,
    `Concise.NativeIncidenceDiagram.LocalCheck.check,
    `Concise.NativeIncidenceDiagram.LocalCheck.Single,
    `Concise.NativeIncidenceDiagram.LocalCheck.Supported,
    `Concise.NativeIncidenceDiagram.LocalCheck.Delete,
    `Concise.NativeIncidenceDiagram.RowSeparation,
    `Concise.NativeIncidenceDiagram.LocalData,
    `Concise.NativeIncidenceDiagram.LocalGround,
    `Concise.NativeIncidenceDiagram.Rows,
    `Concise.NativeIncidenceDiagram.row,
    `Concise.NativeIncidenceDiagram.RowRelation,
    `Concise.NativeIncidenceDiagram.MarkedRigidity,
    `Concise.NativeIncidenceDiagram.MarkedRowRigidity,
    `Concise.NativeIncidenceDiagram.LocalBook.rules,
    `Concise.NativeIncidenceDiagram.LocalBook.meaning,
    `Concise.NativeIncidenceDiagram.LocalBook.Equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Repairs,
    `Concise.NativeIncidenceDiagram.LocalBook.Restore,
    `Concise.NativeIncidenceDiagram.LocalBook.Three,
    `Concise.NativeIncidenceDiagram.LocalBook.ReturnPair,
    `Concise.NativeIncidenceDiagram.LocalBook.Covers,
    `Concise.NativeIncidenceDiagram.LocalCheck.sound,
    `Concise.NativeIncidenceDiagram.LocalCheck.delete_iff,
    `Concise.NativeIncidenceDiagram.LocalCheck.single_iff,
    `Concise.NativeIncidenceDiagram.PencilMoves.two_sided_inverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.axis_anisotropy,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_iff,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Repairs.three,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.point,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.fork,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.measure]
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
  for n in basic do
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    for d in deps.visited.toList do
      if forbidden.any (fun f => d.toString.startsWith f) || d == `Rat then
        throwError "Model dependency {d} in {n}"
  let mut statements : Array Json := #[]
  for n in [
    `Concise.NativeIncidenceDiagram.LocalBook.equation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.nonempty_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.unique_nonempty,
    `Concise.NativeIncidenceDiagram.LocalBook.force_separation,
    `Concise.NativeIncidenceDiagram.LocalBook.equation_full,
    `Concise.NativeIncidenceDiagram.LocalBook.certified_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.repairs_full,
    `Concise.NativeIncidenceDiagram.LocalBook.repairs_equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Repairs.three,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.measure,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.full,
    `Concise.NativeIncidenceDiagram.LocalBook.three_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.three_equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.certified,
    `Concise.NativeIncidenceDiagram.LocalBook.independent] do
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
    `Concise.NativeIncidenceDiagram.PencilMoves.fork,
    `Concise.NativeIncidenceDiagram.PencilMoves.divide,
    `Concise.NativeIncidenceDiagram.PencilMoves.two_sided_inverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.axis_anisotropy,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_unique,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_iff,
    `Concise.NativeIncidenceDiagram.LeanPencils.exact_grid,
    `Concise.NativeIncidenceDiagram.LeanPencils.same_rows,
    `Concise.NativeIncidenceDiagram.PencilMoves.local_axis,
    `Concise.NativeIncidenceDiagram.LocalData.row_chart,
    `Concise.NativeIncidenceDiagram.LocalData.separation_iff,
    `Concise.NativeIncidenceDiagram.LocalData.rigidity_iff,
    `Concise.NativeIncidenceDiagram.Clone.counterexample,
    `Concise.NativeIncidenceDiagram.Clone.lift_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.independent,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.measure,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.full,
    `Concise.NativeIncidenceDiagram.LocalBook.three_equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.certified,
    `Concise.NativeIncidenceDiagram.LocalBook.three_chart,
    `Concise.NativeIncidenceDiagram.LocalBook.on_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.separate_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.unique_cover,
    `Concise.NativeIncidenceDiagram.LocalBook.sound_rules,
    `Concise.NativeIncidenceDiagram.LocalBook.delete_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.repairs_chart,
    `Concise.NativeIncidenceDiagram.LocalBook.injective_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.return_point]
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
    `Concise.NativeIncidenceDiagram.PencilMoves.fork,
    `Concise.NativeIncidenceDiagram.PencilMoves.divide,
    `Concise.NativeIncidenceDiagram.PencilMoves.two_sided_inverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.axis_anisotropy,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_unique,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_iff,
    `Concise.NativeIncidenceDiagram.LeanPencils.exact_grid,
    `Concise.NativeIncidenceDiagram.LeanPencils.same_rows,
    `Concise.NativeIncidenceDiagram.PencilMoves.local_axis,
    `Concise.NativeIncidenceDiagram.LocalData.row_chart,
    `Concise.NativeIncidenceDiagram.LocalData.separation_iff,
    `Concise.NativeIncidenceDiagram.LocalData.rigidity_iff,
    `Concise.NativeIncidenceDiagram.Clone.counterexample,
    `Concise.NativeIncidenceDiagram.Clone.lift_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.independent,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.measure,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.full,
    `Concise.NativeIncidenceDiagram.LocalBook.three_equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.certified,
    `Concise.NativeIncidenceDiagram.LocalBook.three_chart,
    `Concise.NativeIncidenceDiagram.LocalBook.on_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.separate_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.unique_cover,
    `Concise.NativeIncidenceDiagram.LocalBook.sound_rules,
    `Concise.NativeIncidenceDiagram.LocalBook.delete_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.repairs_chart,
    `Concise.NativeIncidenceDiagram.LocalBook.injective_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.return_point,
    `Concise.NativeIncidenceDiagram.LocalBook.Realized.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Stores.books,
    `Concise.NativeIncidenceDiagram.LocalBook.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.readouts,
    `Concise.NativeIncidenceDiagram.LocalBook.bootstrap]
  let mut paths : Array Json := #[]
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    unless (env.checked.get.find? root).isSome do throwError "Missing proof {root}"
    for n in blocked do
      if deps.visited.contains n then throwError "Unexpected theorem {n} in {root}"
    if geometric.contains root then
      for n in extraBlocked do
        if deps.visited.contains n then throwError "Unexpected shortcut {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.inverse then
      for n in [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ground,
    `Concise.NativeIncidenceDiagram.PencilMoves.inverse_reverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.two_sided_inverse,
    `Concise.NativeIncidenceDiagram.PencilMoves.undo,
    `Concise.NativeIncidenceDiagram.PencilMoves.divide] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.measure then
      for n in [
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_iff,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_unique,
    `Concise.NativeIncidenceDiagram.PencilMoves.metric_complement] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.norm then
      for n in [
    `Concise.NativeIncidenceDiagram.PencilMoves.axis_anisotropy,
    `Concise.NativeIncidenceDiagram.PencilMoves.norm_zero,
    `Concise.NativeIncidenceDiagram.PencilMoves.pairing_unique] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.full then
      for n in [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.fork,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.point,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_box] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.LocalData.row_chart then
      for n in [
    `Concise.NativeIncidenceDiagram.PencilMoves.local_axis,
    `Concise.NativeIncidenceDiagram.LeanPencils.same_rows,
    `Concise.NativeIncidenceDiagram.LeanPencils.exact_grid] do
        unless deps.visited.contains n do throwError "Proof {root} is missing {n}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.bootstrap then
      for n in [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.full,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.joint,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.readouts,
    `Concise.NativeIncidenceDiagram.LocalBook.unique_cover,
    `Concise.NativeIncidenceDiagram.LocalBook.factor,
    `Concise.NativeIncidenceDiagram.LocalBook.Stores.books,
    `Concise.NativeIncidenceDiagram.LocalBook.Stores.carries,
    `Concise.NativeIncidenceDiagram.LocalBook.LocalChecked.replay,
    `Concise.NativeIncidenceDiagram.LocalCheck.sound,
    `Concise.NativeIncidenceDiagram.LocalBook.sound_rules,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.rigid,
    `Concise.NativeIncidenceDiagram.TransferBook.Joint.intertwines,
    `Concise.NativeIncidenceDiagram.TransferBook.exists_joint] do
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
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-intrinsic-recovery/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
