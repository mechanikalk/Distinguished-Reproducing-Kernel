import NativeFlowDual
import Lean

/-! Construct a new, empty kernel environment for each family of proofs.
Collect the subterms from the source environment, which is discarded as
a source of typing judgments when replay starts. Reject all axiom,
quotient, partial and unsafe declarations. The kernel itself regenerates
the constructors and recursors. The audit compares the requested ones.
-/
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean

private def named (ns : List Name) : Json :=
  toJson ((ns.toArray.qsort Name.lt).map Name.toString)

/- The elaborator normalizes private names from different modules to
the same short name. Submit directly to the type-checking kernel with
the original full names, including all private module components. -/
private def checkKernel (input : Std.HashMap Name ConstantInfo) (start : Environment) :
    IO Environment := do
  let mut pending : Array (Name × NameSet × Declaration) := #[]
  for (n, c) in input.toList do
    let mut deps := c.getUsedConstantsAsSet
    let decl : Declaration ← match c with
      | .thmInfo v => pure (.thmDecl v)
      | .defnInfo v => pure (.defnDecl v)
      | .opaqueInfo v => pure (.opaqueDecl v)
      | .inductInfo v => do
        if v.all.head? != some n then continue
        deps := {}
        let mut types := #[]
        for name in v.all do
          let info := input[name]!.inductiveVal!
          let mut ctors := #[]
          for dep in info.type.getUsedConstants do deps := deps.insert dep
          for key in info.ctors do
            let typ := input[key]!.type
            for dep in typ.getUsedConstants do deps := deps.insert dep
            ctors := ctors.push ({ name := key, type := typ } : Constructor)
          types := types.push ({ name, type := info.type, ctors := ctors.toList } : InductiveType)
        for name in v.all do deps := deps.erase name
        pure (.inductDecl v.levelParams v.numParams types.toList false)
      | .ctorInfo _ | .recInfo _ => continue
      | _ => throw (IO.userError s!"Unsupported {n}")
    pending := pending.push (n, deps, decl)
  let mut k := start.toKernelEnv
  while !pending.isEmpty do
    let mut todo := #[]
    for (n, deps, decl) in pending do
      if deps.toList.all (fun m => (k.find? m).isSome) then
        match k.addDeclCore 0 decl none with
        | .ok after => k := after
        | .error ex => throw (IO.userError s!"Kernel rejected {n}: {← ex.toMessageData {} |>.toString}")
      else
        todo := todo.push (n, deps, decl)
    if todo.size == pending.size then
      for (n, deps, decl) in todo do
        if let .inductDecl .. := decl then
          IO.println s!"Blocked {n} on {deps.toList.filter (fun m => (k.find? m).isNone)}"
      throw (IO.userError s!"Unresolved kernel dependencies for {todo[0]!.1} ({todo.size} pending)")
    pending := todo
  return Environment.ofKernelEnv k

private def verifyFamily (env : Environment) (roots : List Name) (defs : Bool := false) : IO Json := do
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut inds : List Name := []
  for r in roots do
    match defs, env.checked.get.find? r with
    | false, some (.thmInfo _) => pure ()
    | true, some (.defnInfo _) => pure ()
    | _, _ => throw (IO.userError s!"Unexpected root kind {r}")
    let (_, closure) := ((CollectAxioms.collect r).run env).run {}
    for n in closure.visited.toList do
      if input.contains n then continue
      let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
      if c.isAxiom || c.isUnsafe || c.isPartial then throw (IO.userError s!"Rejected {n}")
      match c with
      | .quotInfo _ => throw (IO.userError s!"Quotient primitive {n}")
      | .inductInfo _ => inds := n :: inds
      | _ => pure ()
      input := input.insert n c
  for n in inds do
    let i := input[n]!.inductiveVal!
    for m in i.all ++ i.ctors do
      unless input.contains m do throw (IO.userError s!"Incomplete family {n}, missing {m}")
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throw (IO.userError "Expected empty environment")
  let checked ← checkKernel input start
  unless checked.header.moduleNames.isEmpty && checked.header.trustLevel == 0 do
    throw (IO.userError "Unexpected kernel configuration")
  for (n, c) in input.toList do
    let some d := checked.checked.get.find? n | throw (IO.userError s!"Not replayed {n}")
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throw (IO.userError s!"Constructor {n}")
    | .recInfo a, .recInfo b => unless a == b do throw (IO.userError s!"Recursor {n}")
    | .ctorInfo _, _ | .recInfo _, _ => throw (IO.userError s!"Wrong kind {n}")
    | _, _ => pure ()
    unless c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Changed constant {n}")
  let mut generated := []
  for (n, c) in checked.constants.toList do
    if !input.contains n then
      match c with
      | .recInfo _ => generated := n :: generated
      | _ => throw (IO.userError s!"Unexpected additional declaration {n}")
  let kind := if defs then "definitions" else "proofs"
  IO.println s!"Replayed {roots.length} {kind} from {input.size} declarations, kernel generated {generated.length} additional recursors"
  return Json.mkObj [("roots", named roots), ("submitted", named input.keys),
    ("inductives", named inds), ("generated_recursors", named generated),
    ("checked_size", toJson checked.constants.toList.length),
    ("initial_size", toJson start.constants.toList.length),
    ("trust_level", toJson checked.header.trustLevel.toNat),
    ("import_count", toJson checked.header.moduleNames.size)]

open Elab Command in
run_cmd do
  let env ← getEnv
  let direct := [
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
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Indexed.fast_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Indexed.end_iff,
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.near_iff]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Missing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.UnitMark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.IsQuadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Rebuild,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Evaluate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Invert,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Signed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Repeatable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Describes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Admitted]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Later,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Printed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.SquareNorm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Ball,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.FastGraph,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.End,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.At,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.GraphThrough,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.Parameter] true
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-intrinsic-limits/kernel-replay.json" report.pretty
