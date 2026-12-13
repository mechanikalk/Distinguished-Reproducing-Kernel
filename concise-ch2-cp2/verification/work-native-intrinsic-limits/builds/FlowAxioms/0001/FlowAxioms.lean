import NativeFlowDual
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
    `NativeFlowApproach,
    `NativeFlowArithmetic,
    `NativeFlowBase,
    `NativeFlowBounds,
    `NativeFlowBoundsAxis,
    `NativeFlowBoundsPair,
    `NativeFlowBridge,
    `NativeFlowChannel,
    `NativeFlowClosed,
    `NativeFlowCompletion,
    `NativeFlowDistance,
    `NativeFlowDistanceCross,
    `NativeFlowDraw,
    `NativeFlowDual,
    `NativeFlowExpr,
    `NativeFlowExprCode,
    `NativeFlowFragment,
    `NativeFlowGap,
    `NativeFlowIndex,
    `NativeFlowLimit,
    `NativeFlowNorm,
    `NativeFlowOrbit,
    `NativeFlowRange,
    `NativeFlowRead,
    `NativeFlowReport,
    `NativeFlowReturn,
    `NativeFlowRoot,
    `NativeFlowRootBounds,
    `NativeFlowRootGraph,
    `NativeFlowRootStream,
    `NativeFlowRow,
    `NativeFlowSample,
    `NativeFlowSampleBase,
    `NativeFlowSampleRoot,
    `NativeFlowSlice,
    `NativeFlowSliceBack,
    `NativeFlowSolution,
    `NativeFlowTolerance,
    `NativeFlowTransport]
  let axiomFree : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Indexed.fast_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Indexed.end_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.identify,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.axis_cap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.bounded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.difference,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.square_speed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.coordinate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.together,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.norm_close,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.norm_speed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.crossed_le,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.restrict,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.smaller,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.unsigned,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.axial_speed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.scale_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.offset_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.weighted,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.near_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.reflect,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Bounds.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.star_near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.from_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.from_arrive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.through_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.graph_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.comparison,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Decodes.fragment,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.channel_recovery,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.scaled_less,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.gap_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.inside_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Cross.literal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Cross.scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.den_pos,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.star_draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.norm_draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.step_draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ClosedTable.initial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.close_of_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ClosedTable.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.single_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ClosedTable.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Words.mate_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Words.add_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Words.multiple_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Words.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Words.scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Words.scaled_multiple,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Words.component_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.toExpr_common,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.toExpr_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.site_drawn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.expr_roundtrip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.code_roundtrip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.toCode_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.toCode_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.clean,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.witness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.filled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.extends_entries,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.return_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.powers,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.from_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Gap.ungroup,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Gap.swap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Gap.expand,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Gap.cross_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Gap.scalar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.axis_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.mark_iff_numeral,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.later_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.trace_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.trace_of_stream,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.stream_of_trace,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Arrive.later,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.speed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.tends_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.arrive_rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.to_arrive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.through_uniform,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.uniform_continuity,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Close.shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.skip_ge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.skip_past,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.resample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.OnTime.shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.real_speed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.star_arrives,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.norm_arrives,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.step_arrives,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.square_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Continuity.reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.uniform_reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.move_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.move_metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.row_to_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.gap_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.factor_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ratio_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.repeatable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.calibrate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.rebuild,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.available,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.edge_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.read_quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.read_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.decode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.flow_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ready_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Ready.reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Ready.transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Channel.transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.read_back,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.recognition,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.RecognizedChannel.admitted,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.motions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.one_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.numeral_pos,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.exact_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.moving_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.rate_le,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.rate_pos,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.Interval.upper,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.Interval.cross,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.Interval.middle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.Interval.widen,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.Interval.near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.graph_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.total_le,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.late,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.past,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.low,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.high,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.belongs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Moving.coupled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.axis_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Sample.step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.sample_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.sample_reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.uniform_sample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.RapidCode.later,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.RapidCode.finish,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Sample.pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Sample.triple,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Sample.through,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Sample.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Sample.interleave,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Sample.square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.TableLimits.graph,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.table_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.flowBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.flowBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.flowBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.flowBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runFlows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_flows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.selected_flows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.return_flows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_flow_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.positive_mark_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.positive_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.positive_code,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.square_norm_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ball_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.near_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.shift_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.expr_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.printed_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.later_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.positive_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.norm_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ball_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.near_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.fast_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.end_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.at_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.graph_transfer]
  let intrinsicProofs : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.TableLimits.graph,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.shift_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.expr_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.printed_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.later_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.positive_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.norm_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.ball_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.near_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.fast_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.end_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.at_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.graph_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.comparison,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.calibrate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.rebuild,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.available,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.edge_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.read_quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.read_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.decode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.clean,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.witness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.filled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.extends_entries,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.return_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.powers,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.from_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Fragment.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Decodes.fragment,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.identify,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.bootstrap]
  let mut allProofs : Std.HashSet Name := {}
  let mut paths : Array Json := #[]
  for root in axiomFree do
    let some (.thmInfo _) := env.checked.get.find? root | throwError "Missing proof {root}"
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    for n in deps.visited.toList do
      let label := n.toString
      if intrinsicProofs.contains root && (["Nat", "Int", "Float", "List", "Rat"].any (fun key => label.startsWith key) ||
           ["LocalBook.Three", "LocalBook.Restore", "LocalBook.Profile.Projective.power", "LocalBook.LocalCheck."].any (fun key => label.contains key)) then
        throwError "Numerical or completed path {n} in {root}"
      if intrinsicProofs.contains root && ["LocalBook.Axis.", "LocalBook.PointCheck.", 
           "LocalBook.Pressure.", "LocalBook.Profile.Uniform",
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
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-intrinsic-limits/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
