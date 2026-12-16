import NativeCheckerSolution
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
    `NativeCheckerEncode,
    `NativeCheckerGates,
    `NativeCheckerLanguage,
    `NativeCheckerLookup,
    `NativeCheckerReach,
    `NativeCheckerRepair,
    `NativeCheckerReplay,
    `NativeCheckerReturn,
    `NativeCheckerSignals,
    `NativeCheckerSolution,
    `NativeCheckerSound,
    `NativeCheckerSteps,
    `NativeCheckerStrength]
  let pureNames : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Step,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Program,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Same,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Contains,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Covers,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Locate,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Replay,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Accept,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Aligned,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Coded,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Line,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Encoded,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Within,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.RadialProgram,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Reached,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Criterion,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Verified,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.strengthened,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.meaning,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Repair]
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
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.encode,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.number,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.code,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.program,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.pencil_gates,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.direct_gates,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.direct_sound,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_numeral,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.replay_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.replay_append,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.contains_output,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.cover_of_subset,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.replay_weaken,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.gather,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.reached_closed,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.point_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.repair,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Repair.conclusion,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.table_model,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.every_instruction,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.restore,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.keys,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.unique_code,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.accepts_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.exact_replay,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.complete,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.on_points,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.member,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.name_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.names_hold,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.names_valid,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.name_missing,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.numeral_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.covers_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.criterion,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.comparable,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.unchanged,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.fixed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.certificate_at,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.transport_repair,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.fold,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.feedback,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.gate_read,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_mem,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.same,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.contains,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.covers,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.replay,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.sound_of_gates,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.contains_read,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.covers_read,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.covers_subset,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.sound,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.final_test,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.next_test,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.numbered_step,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.code_line,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.verified,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.assertion,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.move_support,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.same_solutions,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.geometric_iff]
  for n in axiomFree do
    unless (env.checked.get.find? n).isSome do throwError "Missing constructive target {n}"
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "Unexpected axiom dependency in {n}: {ax}"
  let numerical := [`Int.add,`Int.mul,`Int.neg,`Int.sub,`Int.le,`Int.lt,`Nat.mul,`Nat.add,`Nat.sub,`Nat.pow,`Nat.lt,`Nat.le]
  for n in numerical do
    unless (env.checked.get.find? n).isSome do throwError "Missing numerical symbol {n}"
  let basic : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.encode,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.number,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.code,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.program,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.pencil_gates,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.direct_gates,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.direct_sound,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_numeral,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.replay_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.replay_append,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.contains_output,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.cover_of_subset,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.replay_weaken,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.gather,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.reached_closed,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.point_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.keys,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.unique_code,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.accepts_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.exact_replay,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.complete,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.on_points,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.member,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.name_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.names_hold,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.names_valid,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.name_missing,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.numeral_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.covers_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.criterion,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.gate_read,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_mem,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.same,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.contains,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.covers,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.GateRead.replay,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.sound_of_gates,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.contains_read,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.covers_read,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.covers_subset,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.sound,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.final_test,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.next_test,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.numbered_step,
    `Concise.NativeIncidenceDiagram.LocalBook.PointCheck.code_line]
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
  for n in axiomFree do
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
  let geometric := axiomFree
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
    if [`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.point_iff,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.sound_of_gates,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.direct_sound,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.criterion,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.direct_gates,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.pencil_gates].contains root then
      for n in deps.visited.toList do
        if n.toString.startsWith "Concise.NativeIncidenceDiagram.LocalCheck." ||
           n.toString.startsWith "Concise.NativeIncidenceDiagram.LocalBook.Three" ||
           [`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Aligned,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Coded,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Encoded,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.Line,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.locate_iff,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.accepts_iff].contains n then
          throwError "Prior checker dependency {n} in {root}"
        if [`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.point_iff,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.sound_of_gates,`Concise.NativeIncidenceDiagram.LocalBook.PointCheck.pencil_gates].contains root &&
           n == `Concise.NativeIncidencePlane.Numeral then
          throwError "Numbering in {root}"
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
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-point-checker/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
