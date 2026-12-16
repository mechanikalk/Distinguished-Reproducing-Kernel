import NativeAreaDual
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.builds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.bootstrap_areas,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.shift_eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.shift_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.regular_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.chart_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.chart_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.scale_replace,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.probe_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_operations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_inverse_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_inverse_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_bit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_both_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_either_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_gates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_truth,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_by_columns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_product_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_difference_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_sum_columns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_sum_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.chord_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.from_metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_sign,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.repeat_area,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.signed_ratio_replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.from_metric_replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_input_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_state_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.sample_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.secant_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.secant_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.finite_sound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.finite_complete,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.normalise,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.any_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.signed_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.signed_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.gram_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.gram_quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.gram_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.complement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.odd_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.cube_odd,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.reciprocal_odd,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.dual_odd,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_minus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_power_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_power_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_power_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_power_unique_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_power_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_power_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.area_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.measure_forces,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.measure_frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.ratio_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.pole_forced,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.mirror_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.survey_sound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.realized_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.RealizedTable.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.symmetry_limit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.sample_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.sample_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.secant_forces,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_opposite_shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.signed_volume,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.signed_volume_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.shift_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.shuffle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.solve_slope,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.slope_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.step_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.stretch_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.stretch_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.stretch_slope,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.survey_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.survey_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.survey_calibration,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.survey_replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.survey_state,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.mirror_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.mirror_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.mirror_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_turn_cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_witness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_distinct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_fails,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_volume,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_obstruction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_not_generated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_counterexample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_keeps,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_actions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_selected,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_movable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_projects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_kernel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_pole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_incidence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_entry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_common_cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_shift_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_scale_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_agree_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_recompute,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.transpose_generated_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.slope_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.slope_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_cross,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_factor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_shift_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_stretch,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_entry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_det,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_area,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_expand,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_columns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_change,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_self,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_left,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_right,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_comp,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_mix_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_mix_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_mix_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_mix_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_mix_diff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_vec_intro,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_vec_frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_vec_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_vec_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_vec_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_vec_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_shift_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.wedge_stretch]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.generate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.generated_by_area,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.exact_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.RealizedTable.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.area_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.areaBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.areaBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.areaBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.areaBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runArea,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_area,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.area_agreement]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaProduct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaSum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaDifference,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaInverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaBit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaBoth,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaEither,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaPower]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.ChartAt,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.Regular,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.Secant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.Measured,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.Ratio] true
  let streams ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.GramAreas,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaQuadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.AreaSpread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.SignedRatio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.FromMetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.RepeatArea] true
  let state ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.FiniteRatio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.Reflects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.Samples,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.Survey,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.RealizedTable] true
  let localLaws ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.sample_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.any_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.gram_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.volume_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw.survey_iff]
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("signals", streams), ("whole", state),
    ("probe", localLaws), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-projective-area/kernel-replay.json" report.pretty
