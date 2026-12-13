import NativeDirectionDual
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.row_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.difference_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.slopes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.align_radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.align_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.orbit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.row_to_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed.compute,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.clear_from_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.fixed_diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.form_cancel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Reading.next,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Reading.count,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Count.induction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.mark_power,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed.counting,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.column_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.norm_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.column_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.increment,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.clean,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.centered,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.centered_motion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.transitive_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.sweep_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.all_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.rays_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.column_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.directed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.cube_factor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.cube_defect,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.cube_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ray_two_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.fixed_cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.fixed_cube_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.diagonal_of_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.orbits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.labels_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.period_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.selected_iff_fresh,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.selected_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.shift_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.form_pair_eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.motion_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.moved_cubes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.moved_pair_eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.pair_of_action_fresh,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.pair_of_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.action_iff_fresh,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.action_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.PlaneData.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.geometry_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Raw.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.midpoint_panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.midpoint_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.half,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.half_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed.midpoint_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed.half,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.swap_radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.normalized_transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.pull_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Sweep.rays,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.relabel_directions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.relabel_sweep,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.all_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.line_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.sweep_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.unit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.normalized_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.bridge_of_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Interpolation.crossed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Interpolation.shift_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Interpolation.four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Interpolation.middle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.interpolate_fresh,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.interpolate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.table_bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.label_bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.label_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.action_of_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.reciprocal_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.label_forms,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.column_motions_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.full_motions_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.same_actions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.movable_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.joint_motions_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.joint_full_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.transport_selection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.inverse_selected,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.opposite_turning,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.turning_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.unit_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.two_orientations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.compare_selected,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.selection_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.selection_asymmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.mobile_of_directed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.displacement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.vertical_of_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.opposite_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.mirror_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.mirror_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.fixed_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.central_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.basis_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.central_phase,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.pair_first,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.pair_second,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_coordinates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_second,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.pairing_transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.thin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.mobile_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Homogeneous.transitive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Homogeneous.thin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.homogeneous,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.PlaneData.mobile,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.plane_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.PlaneData.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.exponent_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.add_paths,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.multiply_paths,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.power_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.power_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.power_add_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.power_mul_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_identity,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.phase_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.selected_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.reflection_of_opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.turning_of_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.turning_of_selected,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.selected_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.selected_phase,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.origin_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.matches_movable_clean,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.movable_diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.matches_movable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.movable_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.joint_radius,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed.orbits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.factor_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ratio_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.repeatable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.origin_range,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ratio_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.norm_prod,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.unit_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Gap.ungroup,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Gap.swap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Gap.expand,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Gap.cross_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Gap.scalar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.axis_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.axis_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.gap_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.unit_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.scale_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.unit_ray,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.scale_same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.scale_ray,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.scale_ray_nonunit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.scale_ray_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Mobile.decode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.exact_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.observed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.paired,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Returns.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.returns_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Raw.at_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.orientation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.turn_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Raw.orient,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Raw.two,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.reading_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.SignComparison.distinct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.compare_signs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.PlaneData.signs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Reading.signs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed.signs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.calibrate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.raw_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.projective_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Raw.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.raw_signed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.single_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Raw.solution]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Returns.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.exact_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.direction_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.returns_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.directionBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.directionBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.directionBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.directionBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runDirection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_direction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.direction_agreement]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Next,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Count,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ScalarAt,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Returns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Projects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ScaleTest,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Raw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.AxialLabels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Movable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ColumnMotions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.FullMotions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.JointMotions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.JointFull,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Observed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.AxisAt]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Normalized,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.HasUnit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.AllRays,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ColumnRays,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.ReachesLine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Sweep,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Transitive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Homogeneous,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Thin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.MirrorAt] true
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-direction-recovery/kernel-replay.json" report.pretty
