import NativePolarTransportDual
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.negative,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.push_transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.pull_transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.along_direct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_bit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_both_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_either_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.direct_area_operations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.first_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.anisotropic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.clean,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.closure,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.from_one_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.closure_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.symmetry_limit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.abelian_of_planar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.central_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.conjugate_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.conjugate_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.conjugate_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.axial_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Datum.spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Datum.anchor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.datum_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.datum_local,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.partners_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.old_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Datum.partner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.on_flags,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.identify,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.decode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.gram_channels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.gram_values,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.kernel_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.kernel_bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.negative_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.pole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.table_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.dual_on_flags,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.dual_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.table_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_evaluate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_conjugate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.evaluate_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.evaluate_vertical,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.evaluate_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_axial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_hit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_combine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.incidence_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.pair_hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_by_columns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_product_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_complement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.direct_gram,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.missing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.unit_mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.decode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.radial_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.parallel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.slide,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.step_on,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.sample_fields,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.area_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.area_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.area_difference,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.volume,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.signed_volume,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.chart_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.sample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.secant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.measured,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.signed_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.witness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.every,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.axis_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.equivalence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.conjugate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.pairing_on,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.add_point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.area,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.stretch_on,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.stretch,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.lift_ray,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.grid_on,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.adjoint,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.anchor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.projective_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.projective_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.projective_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.projective_plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.denom,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.gram,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.projective_pair_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.projective_star_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.form_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.denom_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.compact_live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.compact_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.metric_on_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.metric_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_spine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_adjoint,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_drawing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_abelian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_plane_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.tangent_origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.tangent_collapse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Tests.origin_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Tests.form_edge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Tests.anchor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_difference_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_sum_columns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_sum_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_minus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.area_power_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.direct_area_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.finite_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.signs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.fold_injective,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.fold_missing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.no_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.axis_split,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.mark_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.mark_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.mark_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.mark_central,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.mark_square_sign,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.square_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.direct_rec_equations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.direct_rec_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.direct_area_power_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.pair_grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.pair_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.pair_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.pair_hit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.live_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.project_to_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.project_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.measure_under,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.measure_direct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.read_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.read_sign,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.read_both,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.at_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.parallel_under,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.spine_under,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.regenerate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.unit_area,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.UniformArea.tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.tangent_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Tests.consistent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.scalars,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.normalized,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.shear_first,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.shear_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.consistent_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.consistent_of_planar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.signed_equations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.dual_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.FromOne.determines,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.determined,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.finite_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.reflects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.radial_guard,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.samples,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.survey,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.dual_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.survey_iff_direct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.kernel_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.transport_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Lift.action_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.change_transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.actions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.transports,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Twin.respects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.turn_twice,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Twin.reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.twin_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Twin.same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Twin.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.flag_lift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.unit_response,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.agrees_uniform,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.tests_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.tests_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.tests_uniform,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.consistent_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.unique_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.generate_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.flags,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.separate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.realization]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.exact_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.closed_solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polarTransport_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polarTransportBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polarTransportBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polarTransportBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polarTransportBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runPolarTransport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_polarTransport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polarTransport_agreement]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Central,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Consistent]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Twin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Pull,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.FlagPlane] true
  let streams ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Tangent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Response,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.UniformArea] true
  let state ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Site,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Datum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners] true
  let localLaws ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.adjoint_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint.product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.anisotropic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.pair_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.direct_gram,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.metric_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.scalars,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.normalized]
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("signals", streams), ("whole", state),
    ("probe", localLaws), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-polar-transport/kernel-replay.json" report.pretty
