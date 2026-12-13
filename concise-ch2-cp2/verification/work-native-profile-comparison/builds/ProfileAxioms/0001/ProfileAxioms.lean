import NativeProfileSolution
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
    `NativeProfileArithmetic,
    `NativeProfileBound,
    `NativeProfileBoundFinite,
    `NativeProfileBoundPath,
    `NativeProfileBoundRapid,
    `NativeProfileBridge,
    `NativeProfileBridgeTerms,
    `NativeProfileCodes,
    `NativeProfileComparison,
    `NativeProfileDrawn,
    `NativeProfileFunction,
    `NativeProfileGrid,
    `NativeProfileInteger,
    `NativeProfileIteration,
    `NativeProfileMetric,
    `NativeProfileOnto,
    `NativeProfileOrientation,
    `NativeProfilePairing,
    `NativeProfilePath,
    `NativeProfilePathBalance,
    `NativeProfilePathLanguage,
    `NativeProfilePathRatio,
    `NativeProfileProbe,
    `NativeProfileRealize,
    `NativeProfileResults,
    `NativeProfileReturn,
    `NativeProfileRows,
    `NativeProfileSeparate,
    `NativeProfileSequence,
    `NativeProfileSolution,
    `NativeProfileStar,
    `NativeProfileTables,
    `NativeProfileTerms,
    `NativeProfileTransport,
    `NativeProfileUniform]
  let axiomFree : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.successor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ratio_real,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.certificate_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_drawn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.sample_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_lift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_extend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.family_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.bound_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.sample_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_path_limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_path_inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_path_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Axial.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.ray,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.same_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.term,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.window,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.code_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.eval,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.encoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.polar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.covers,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.matches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.comparison_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rows_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.preimage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.graph,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Selects.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Selects.bundle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.function_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.opposite_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.conjugate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.int_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.link_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.link_neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.link_nat,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.int_link,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.int_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.int_less,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.nat_le,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Preserves.justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Preserves.iterate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.depths_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AllDepths.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.checks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.checked_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.checked_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.read_back,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_coverage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.loop_iff_obstruction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.irreflexive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.row_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.metric_iff_stable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.triple_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.anisotropy,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.axis_point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.axis_incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.onto_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.arrivals_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.onto_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Agreement.points,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.action_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.point_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.two_actions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.map_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.neg_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.clean,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.loop_of_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.loop_iff_path_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.no_loop_iff_path,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.balance_swap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.balance_cycle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_steps,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_first_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_balance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reached_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_of_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_minus_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.edge_norms,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reached_or_reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ratio_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTests.refl,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTests.symm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTests.trans,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polar_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polar_window_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.zero_rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTable.compare,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTable.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.finite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.clean_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.row_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.metric_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.comparisons,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.results,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.attach_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.attach_models,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.earlier_stage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Preserves.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.criterion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.criterion_preserved,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Matches.symm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Matches.trans,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.matches_iff_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Matches.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.matches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unique_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.matches_iff_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.stable_iff_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unique_points,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.no_inverse_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.exact_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.same_sample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reached_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.norm_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.within,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.tends,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.arrival,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.family_closed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.all_replays,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.fold_back,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.star_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.scalar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.covers_iff_scalar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.term_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.term_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.term_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.map_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.window_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.tests_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unique_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.prefixes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Prefix.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Prefix.extend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.uniform_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.codes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.pull,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.upgrade]
  let intrinsicProofs : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.comparison_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rows_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.onto_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTable.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.two_actions]
  let mut allProofs : Std.HashSet Name := {}
  let mut paths : Array Json := #[]
  for root in axiomFree do
    let some (.thmInfo _) := env.checked.get.find? root | throwError "Missing proof {root}"
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    for n in deps.visited.toList do
      let label := n.toString
      if intrinsicProofs.contains root && ["LocalBook.Axis.", "LocalBook.PointCheck.", "LocalCheck.",
          "NativeClosureProof.", "LocalBook.Pressure.", "LocalBook.Profile.Uniform",
          "LocalBook.Profile.WeakLifts"].any (fun s => label.contains s) then
        throwError "Shortcut {n} in {root}"
      if ["Three.irreflexive", "Three.row_laws", "Three.metric_iff_stable", "Three.rigidity",
          "solution_isomorphism", "solution_exists", "marked_unique"].any
            (fun s => label == "Concise.NativeIncidenceDiagram.LocalBook." ++ s) then
        throwError "Global theorem {n} in {root}"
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
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-profile-comparison/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
