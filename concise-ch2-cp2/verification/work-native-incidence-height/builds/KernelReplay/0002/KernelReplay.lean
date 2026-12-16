import NativeIncidenceHeightEntry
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_height_recovery]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.stage_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.height_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.full_of_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.within_of_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.joint_height,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.no_four_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.incidence_rectangle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.height_from_corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.at_height_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.two_coordinates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.unit_and_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_volume,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_negative,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_partners,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.joint_partners,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_partners_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.output_readback,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.independent_bounds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.fourth_unreadable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.fourth_bounds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.high_source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.early_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.first_stage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.first_low,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.square_low,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.low_source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.square_source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.action_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.action_along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.same_actions,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.paired_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.pair_along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.same_pairs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.same_partners,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.same_products,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.same_pairings,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.same_inverses,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.power_links,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.power_index_along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.on_links,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.power_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.power_line_along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.power_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.power_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.power_frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.power_variation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SurveyInput.orbit_source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.power_source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.power_return_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.first_power_source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.narrow_along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowStages.move,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowReading.move,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowReading.move_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.incidence_table_along,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.incidence_repeat,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.incidence_same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.stages_equiv,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_factor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.paired_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.factor_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.product_at_height,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_factor_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_links,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.narrow_cut,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowStages.seed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowStages.more,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_orbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.bounds_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.joint_height_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.height_equation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.whole_joint_height,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.start_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.incidence_reading_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.geometry_from_incidence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.geometry_normalization,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.geometry_without_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.state_geometry_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.unmarked_geometry_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.incidence_plane,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.scale_only,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison.exact_geometry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.carry_at_index,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.carry_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.role_eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.fix_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.transport_chosen,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.coupled_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.transport_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.same_symmetries,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.unit_suffices,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_sufficient,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.origin_pin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.unit_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.unit_neighbors,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.move_neighbors,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.two_neighbors,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.thin_of_no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxisCover.axis_of_distinct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.separated_of_distinct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ProbeFrame.source_of_no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_track,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_evolve,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.height_feedback,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.first_witness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.fourth_witness]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Narrow,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowStages,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowReading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HeightTable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WithinHeight,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FillsHeight,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HeightPartner]
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", definitions), ("intrinsic", intrinsic), ("all", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-incidence-height/kernel-replay.json" report.pretty
