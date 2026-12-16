import NativePolarLawSolution
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativePolarArithmeticDirect,
    `NativePolarBounded,
    `NativePolarCommutation,
    `NativePolarConjugation,
    `NativePolarCoordinates,
    `NativePolarCoordinatesTurns,
    `NativePolarCrossing,
    `NativePolarDefinite,
    `NativePolarDomains,
    `NativePolarDouble,
    `NativePolarDrawing,
    `NativePolarEdge,
    `NativePolarEvaluation,
    `NativePolarHermitian,
    `NativePolarImaginary,
    `NativePolarInner,
    `NativePolarLawSolution,
    `NativePolarMarkPair,
    `NativePolarMembership,
    `NativePolarMetricDirect,
    `NativePolarNames,
    `NativePolarNull,
    `NativePolarParallel,
    `NativePolarPointGroup,
    `NativePolarProduct,
    `NativePolarReciprocal,
    `NativePolarRelabel,
    `NativePolarRelational,
    `NativePolarRight,
    `NativePolarRoots,
    `NativePolarSeparation,
    `NativePolarSequences,
    `NativePolarStability,
    `NativePolarSums,
    `NativePolarTranslationDirect]
  let pureNames : List Name := [
    `Concise.NativeIncidenceDiagram.Inner,
    `Concise.NativeIncidenceDiagram.InnerTest,
    `Concise.NativeIncidenceDiagram.RelationalOperators,
    `Concise.NativeIncidenceDiagram.AdditiveSymmetry,
    `Concise.NativeIncidenceDiagram.StableEquality,
    `Concise.NativeIncidenceDiagram.UniqueGrid,
    `Concise.NativeIncidenceDiagram.GridGroup,
    `Concise.NativeIncidenceDiagram.LocalBook.extra,
    `Concise.NativeIncidenceDiagram.LocalBook.extended,
    `Concise.NativeIncidenceDiagram.LocalBook.readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Membership,
    `Concise.NativeIncidenceDiagram.LocalBook.DirectLaws,
    `Concise.NativeIncidenceDiagram.LocalBook.SameRow,
    `Concise.NativeIncidenceDiagram.LocalBook.PointNames,
    `Concise.NativeIncidenceDiagram.LocalBook.FiniteReadings,
    `Concise.NativeIncidenceDiagram.LocalBook.RadialExtensionality,
    `Concise.NativeIncidenceDiagram.LocalBook.RowRepresentation]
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
    `Concise.NativeIncidenceDiagram.PencilMoves.mul_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.add_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.right_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.left_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.conj_involutive,
    `Concise.NativeIncidenceDiagram.PencilMoves.double_commute,
    `Concise.NativeIncidenceDiagram.PencilMoves.edge_pairing,
    `Concise.NativeIncidenceDiagram.PencilMoves.relational_operators,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_grid,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_add,
    `Concise.NativeIncidenceDiagram.PencilMoves.row_representation,
    `Concise.NativeIncidenceDiagram.PencilMoves.radial_extensionality,
    `Concise.NativeIncidenceDiagram.PencilMoves.negative_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.square,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.normalized,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hyperbolic_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.orientations,
    `Concise.NativeIncidenceDiagram.PencilMoves.finite_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.finite_witnesses,
    `Concise.NativeIncidenceDiagram.LocalBook.membership_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.single_iff_three,
    `Concise.NativeIncidenceDiagram.LocalBook.twenty_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.twenty,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.membership,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.members,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_equivalence,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.direct,
    `Concise.NativeIncidenceDiagram.LocalBook.direct_iff]
  for n in axiomFree do
    unless (env.checked.get.find? n).isSome do throwError "Missing constructive target {n}"
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "Unexpected axiom dependency in {n}: {ax}"
  let numerical := [`Int.add,`Int.mul,`Int.neg,`Int.sub,`Int.le,`Int.lt,`Nat.mul,`Nat.add,`Nat.sub,`Nat.pow,`Nat.lt,`Nat.le]
  for n in numerical do
    unless (env.checked.get.find? n).isSome do throwError "Missing numerical symbol {n}"
  let basic : List Name := [
    `Concise.NativeIncidenceDiagram.PencilMoves.mul_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.add_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.right_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.left_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.conj_involutive,
    `Concise.NativeIncidenceDiagram.PencilMoves.double_commute,
    `Concise.NativeIncidenceDiagram.PencilMoves.edge_pairing,
    `Concise.NativeIncidenceDiagram.PencilMoves.relational_operators,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_grid,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_add,
    `Concise.NativeIncidenceDiagram.PencilMoves.row_representation,
    `Concise.NativeIncidenceDiagram.PencilMoves.radial_extensionality,
    `Concise.NativeIncidenceDiagram.PencilMoves.negative_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.square,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.normalized,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hyperbolic_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.orientations]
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
    `Concise.NativeIncidenceDiagram.PencilMoves.mul_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.add_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.right_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.left_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.conj_involutive,
    `Concise.NativeIncidenceDiagram.PencilMoves.double_commute,
    `Concise.NativeIncidenceDiagram.PencilMoves.edge_pairing,
    `Concise.NativeIncidenceDiagram.PencilMoves.relational_operators,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_grid,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_add,
    `Concise.NativeIncidenceDiagram.PencilMoves.row_representation,
    `Concise.NativeIncidenceDiagram.PencilMoves.radial_extensionality,
    `Concise.NativeIncidenceDiagram.PencilMoves.negative_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.square,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.normalized,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hyperbolic_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.orientations,
    `Concise.NativeIncidenceDiagram.PencilMoves.finite_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.finite_witnesses,
    `Concise.NativeIncidenceDiagram.LocalBook.membership_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.single_iff_three,
    `Concise.NativeIncidenceDiagram.LocalBook.twenty_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.twenty,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.membership,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.members,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_equivalence,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.direct,
    `Concise.NativeIncidenceDiagram.LocalBook.direct_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mul_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.anisotropy,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_radial_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.compact_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.metric_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.irreflexive,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.rigidity,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.point_laws,
    `Concise.NativeIncidenceDiagram.PencilMoves.grid_translate,
    `Concise.NativeIncidenceDiagram.PencilMoves.direct_operators,
    `Concise.NativeIncidenceDiagram.LocalBook.marked_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.laws] do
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
    `Concise.NativeIncidenceDiagram.PencilMoves.mul_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.add_assoc,
    `Concise.NativeIncidenceDiagram.PencilMoves.right_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.left_dist,
    `Concise.NativeIncidenceDiagram.PencilMoves.conj_involutive,
    `Concise.NativeIncidenceDiagram.PencilMoves.double_commute,
    `Concise.NativeIncidenceDiagram.PencilMoves.edge_pairing,
    `Concise.NativeIncidenceDiagram.PencilMoves.relational_operators,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_grid,
    `Concise.NativeIncidenceDiagram.PencilMoves.stable_iff_add,
    `Concise.NativeIncidenceDiagram.PencilMoves.row_representation,
    `Concise.NativeIncidenceDiagram.PencilMoves.radial_extensionality,
    `Concise.NativeIncidenceDiagram.PencilMoves.negative_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.square,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.normalized,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.hyperbolic_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.orientations,
    `Concise.NativeIncidenceDiagram.PencilMoves.finite_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.finite_witnesses,
    `Concise.NativeIncidenceDiagram.LocalBook.membership_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.single_iff_three,
    `Concise.NativeIncidenceDiagram.LocalBook.twenty_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.twenty,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.membership,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.members,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_equivalence,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.direct,
    `Concise.NativeIncidenceDiagram.LocalBook.direct_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mul_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.anisotropy,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_radial_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.compact_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.metric_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.irreflexive,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.track_inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.track_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.track_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.rigidity,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.point_laws,
    `Concise.NativeIncidenceDiagram.PencilMoves.grid_translate,
    `Concise.NativeIncidenceDiagram.PencilMoves.direct_operators,
    `Concise.NativeIncidenceDiagram.LocalBook.marked_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.laws]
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
  let roots := geometric
  let mut paths : Array Json := #[]
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    unless (env.checked.get.find? root).isSome do throwError "Missing proof {root}"
    for n in blocked do
      if deps.visited.contains n then throwError "Unexpected theorem {n} in {root}"
    if geometric.contains root then
      for n in extraBlocked do
        if deps.visited.contains n then throwError "Unexpected shortcut {n} in {root}"
    let model := ["Concise.NativeCompleted", "Concise.NativeCauchyScalarInverse.",
      "Concise.NativeCauchyScalars.Scalar", "Concise.NativeCauchyScalars.ofSequence",
      "Concise.NativeCauchyScalars.sequenceSetoid", "Concise.NativeCauchyScalars.embed",
      "Concise.NativeSelection.", "Concise.NativeRelationSelection.", "Concise.NativeIncidencePlane.ChartMap",
      "Concise.NativeIncidenceDiagram.AxisData", "Concise.NativeIncidenceDiagram.MarkedChart",
      "Concise.NativeIncidenceDiagram.Journal.", "Concise.NativeIncidenceDiagram.TransferBook.meaning"]
    for n in deps.visited.toList do
      if model.any (fun s => n.toString.startsWith s) then throwError "Model dependency {n} in {root}"
      if axiomFree.contains root && (forbidden.any (fun s => n.toString.startsWith s) || n == `Rat) then
        throwError "Arithmetic or model dependency {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.direct then
      for n in [
    `Concise.NativeIncidenceDiagram.LocalBook.single_iff_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.orientations,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.normalized,
    `Concise.NativeIncidenceDiagram.PencilMoves.row_representation,
    `Concise.NativeIncidenceDiagram.PencilMoves.finite_readings,
    `Concise.NativeIncidenceDiagram.PencilMoves.relational_operators] do
        unless deps.visited.contains n do throwError "Missing {n} under {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.drawing_comm then
      for n in [
    `Concise.NativeIncidenceDiagram.PencilMoves.double_commute,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.imag_central,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.fixed_central] do
        unless deps.visited.contains n do throwError "Missing {n} under {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.metric_laws then
      for n in [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.anisotropy,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.compact_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.normalized] do
        unless deps.visited.contains n do throwError "Missing {n} under {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.marked_unique then
      for n in [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.rigidity,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.reading_edge] do
        unless deps.visited.contains n do throwError "Missing {n} under {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Three.point_laws then
      for n in [
    `Concise.NativeIncidenceDiagram.PencilMoves.direct_operators,
    `Concise.NativeIncidenceDiagram.PencilMoves.translate_group] do
        unless deps.visited.contains n do throwError "Missing {n} under {root}"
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
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-polar-laws/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
