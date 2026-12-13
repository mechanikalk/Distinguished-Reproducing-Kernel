import NativeGenerationDual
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.response,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.label_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.label_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_fill,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_linear,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_even,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.calibration_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.calibration_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.candidates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.selected_by_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.scale_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.read_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.read_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.read_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_line,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_entries,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_of_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_single_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chart_compact_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.shifted_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.half_division,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chord_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.half_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.opposite_chords,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.chain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.on_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.mirror_at_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.shared_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.extend_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.project_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.corner_separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.column_transitive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.column_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Verified.state,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.verified_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.verify_by_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.times_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.curve_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.dilation_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_bend_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_curve_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_curve_fresh,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_curve,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.curve_of_cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.symmetric_products,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_slope,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.cube_bend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.axis_of_first,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.diameter,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.neg_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.parallel_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.parallel_orbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.movements_of_maps,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.movements_of_orbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.plane_orbit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.plane_maps_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.separate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.first_line,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.axis_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.at_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.decide_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.zero_or,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.stays,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.reaches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.reciprocity,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.column_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.probe_line,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.change_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.probe_reduction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.compare,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.radial_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.dilation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.movements_of_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.column_of_dilation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.column_maps_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.columns_of_parallel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.unit_neighbor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.first_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.detect_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.detect_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.chord,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftFrame.axis_chain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.antipode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.two_chords,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.equator_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.equator_selection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.reading_independent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.switch_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.flip_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.frame_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.upright,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.right_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.rank,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.bottom,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.vanish,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.first_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.cross,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.at_second,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.normal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.vertical,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.low,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.on_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.transfer_high,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.height,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.strip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.axis_of_low,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.pull,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.calibration,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.horizontal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.split,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.transitive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Frame.incidence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.measure_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.distance_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.angle_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.planar_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Planar.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.produced_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.distance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.angle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Planar.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Planar.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.opposite_outputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.rearrange,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.polar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.rules_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.projects_of_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.total_of_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.projects_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.projects_iff_rules,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.scale_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.calibrate_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.raw_iff_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.probe_hit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.same_probes_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.common_hit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.silent_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.probes_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.probes_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.bend_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.double_curved,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.double_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.curve_cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.curve_labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.curve_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.four_of_panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.four_of_plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.plane_slides_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.reversible_of_origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.reversible,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.movements,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.slides_of_reversible,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.slides_of_motion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.slides_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.sum_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.intrinsic_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.intrinsic_reversible,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.state_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.reads,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.State.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.State.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.identity_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.identity_dilation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.transpose_respects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.anchor_edge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.mirror_of_transpose,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.anchor_of_panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.transpose_of_panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.transpose_iff_thin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.channel_half,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.unit_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.triangle_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.triangle_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.triangle_selection]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Verified.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.exact_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.generation_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.generationBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.generationBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.generationBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.generationBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runGeneration,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_generation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.generation_agreement]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.CubeSlope,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadLabel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Chart,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Calibration,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Measure,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Distance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Angle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Produced,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.State,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Verified]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Switch,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.FlipAxes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slides,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Crossing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ShiftSum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ColumnMaps,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ParallelOrbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Transpose,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.SameProbes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.CommonHit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Silent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.HitRule,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.SilentRule,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.PreservesProbes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.LineTotal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.LineSingle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.LineAxis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Bend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Triangle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Equator] true
  let proportion ← verifyFamily env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Measure,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Distance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Angle] true
  let table ← verifyFamily env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.State,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadQ,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ReadS] true
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("proportion", proportion),
    ("table", table), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-symmetry-generation/kernel-replay.json" report.pretty
