import NativeFrameSolution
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.projective_plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.projective_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.projective_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.projective_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.measurements,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.returns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.kernel_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_checks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.same_translate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.intrinsic_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.relabel_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cubic_interpolation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.extract,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.symmetry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.phases]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.fixed_real_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measures_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measured_domains,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.dual_opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.signed_distinguishes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.anti_excludes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.signed_stabilizer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.strict_separation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.tilted_grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.tilted_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.plus_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.scaled_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.times_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.window,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.answers,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.moved_frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.moved_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.moved_roots,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_dichotomy,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.opposite_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.star_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.power_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.bit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.both_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.either_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.denom_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.first_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.vertical_normal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.vertical_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.height_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.corner_labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.corner_of_labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.base_auxiliary,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cubic_disjoint,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cubic_distinguishes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cubic_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cubic_excludes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.scale_dilation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.vertical_cross_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.second,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Fits.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.fit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.actions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.selected,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.is_corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.convert,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.restore_grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.coordinates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.undo_height,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.from_base,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.tilted_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.height_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.height_radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.height_equal_all,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.height_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.double,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.prepare,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.crossed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.steps,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.defective,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.shift_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic.complement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.refl,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.symm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.trans,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.difference,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.power,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.numeral,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.both,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.either,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.idempotent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.stroke,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.pins,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.forced,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.refl,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.symm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.trans,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.kernel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.signedForm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.denominator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.phase,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.invariant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.central,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.selected,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.FrameAgreement.presents,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.complete_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.kernel_returns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.measures_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exact_measures,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.across_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.across_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.transversal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.rise,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.shear,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.column_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.projection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.cubic_based,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.measured_based,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.Based.candidate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.Based.live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.Based.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.Based.agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.Based.interpret,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.Based.consensus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.decoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.decoded_self,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.cubic_decoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.measured_decoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.second_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.second_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.pairing_from,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.pairing_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.pairing_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.agreement_of_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.add_point_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.scale_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.swap_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.swap_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.pencils,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_add_point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_pencils,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_multiple,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_rows_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.same_of_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.projective_based,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.projective_decoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.projective_agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unit_images,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unit_not_invariant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.coordinates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.same_of_probe_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_rows_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.certified_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.recognize_kernel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.recognize_measures,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.oriented,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.table_recovery,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation.interpolate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.has_reverser,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_moves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_reflection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.restore_frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.exchange_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compatible_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.calibrated_frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.foundations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.from_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.rebuild,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.recognize,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.frame_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.samples_exist,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.samples,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.frameBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.frameBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.frameBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.frameBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runFrames,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_frames,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.selected_frames,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.return_frames,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.KernelFixed.edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.MeasuresFixed.edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.MeasuresFixed.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.MeasuresFixed.agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.respects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.fixes_origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesMeasures.respects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesMeasures.fixes_origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.kernel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.signed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.denominator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.KeepsLabels.edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.direct_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.correspondence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.period,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.of_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cubic_stabilizer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.integer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.gaussian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.lt,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.nat_le,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.int_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.int_less,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.code_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.eval,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.encoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.within,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.realizes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.uniform,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.fast,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.quick,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.tends,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.rapid_to,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.path_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.path_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.sample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.rapid_path,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement.weak_lifts,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.probe_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.checks_normal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.normal_left_auxiliary,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.intrinsic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.point_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.relabel_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.point_probe_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.determines,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.intrinsic_probe_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.point_sum_agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.VerticalUnit.nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_corner_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.vertical_corner_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unit_auxiliary,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.auxiliary_iff]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectivePlus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveTimes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectivePairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.bit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.both,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.either,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.denom,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.FromTable]
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-frame-recovery/kernel-replay.json" report.pretty
