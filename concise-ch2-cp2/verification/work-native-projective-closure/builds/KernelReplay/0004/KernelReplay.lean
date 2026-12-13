import NativeSeedInitial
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.moves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.intrinsic_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.projective_plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.projective_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.projective_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Panel.commute,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.stable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.geometric_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.ring,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.pairing_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.measurements,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.alignment,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.exponent_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.return_iff_grids,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.loop_iff_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.return_iff_recursion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.return_iff_values,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.recompute,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.table_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.clear_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.generated_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.fixed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.closed_values,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.null_closed]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Align.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.reverse_common,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.common_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.aligns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.align_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.align_base,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.change_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.gates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.plus_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.times_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.minus_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.opposite_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.star_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.inverse_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.inverse_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.bit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.complete_of_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.complete_output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.completed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.compact_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.reciprocal_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.read_both,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.movements,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.incidence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.column_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.column_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.cube_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.cube_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.reciprocal_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.dual_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.dual_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.compact_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.dual_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.zero_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.pair_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.direct_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.column_graph,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.sign_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.calibrated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.cube_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.dual_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.dilation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.minus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.bit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.both,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.either,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.recursion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.exponent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.denom,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.opposite_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_pole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.opposite_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.opposite_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_shifts,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.negative,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.dual_constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.table_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.compact_pole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.reciprocal_pole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.unit_split,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.coincident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.table_sign,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.rebuild,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.row_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.slopes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directions.loops,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.separate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.displacement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.vertical_of_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.directed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.completion_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.clean_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Closed.replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.geometric_limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.incidence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.movements,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.geometric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent.panel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.InitialRows.constraints,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.InitialRows.inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.initial_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.InitialTable.completed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.initial_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.InitialTable.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.determined,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.exponent_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.exponent_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.exponent_equations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.exponent_succ,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.exponent_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.cube_exponent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.return_iff_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.exponent_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.no_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites.empty,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites.insert,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites.induction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites.find,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites.onto,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites.colour,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.mark_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.rec_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.rec_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.rec_determined,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.rec_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_next,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.return_iff_opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.rec_succ,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.rec_equations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.rec_solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.rec_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.recursion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.return_iff_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_loop_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.finite_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.signs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mark_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.gap_of_grids,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.same_square_sign,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.fold_injective,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.fold_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.fold_missing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.no_return_of_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.no_return_of_grids,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.no_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Limits.tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.arrival_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.arrival_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.keep_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.joint_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.lower,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.transversal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.rise,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.chord,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.lines,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.pencils,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.link,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.rays,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.vertical,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.first,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.upright,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.height,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.stands,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.second,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.coords,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.vert_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.swap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.axis_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.origin_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.vertical_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.products,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.realize_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.shear,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.mixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.corner_grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.change_corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.across,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.make,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.corner_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.corner_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.compare,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.sum_coords,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.determines,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.realize,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Incidence.point_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.form_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.denom_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.domain_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.metric_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.quadrance_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.spread_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.signed_hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.fixed_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.fixed_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.normalized,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.reverse_denominator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.reverse_metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.negative_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mixed_metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Named.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Mate.reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Mate.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Shift.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.mate_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.shift_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.shift_data,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.machine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.preserve_edge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.mate_ok,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.add_ok,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.multiple_ok,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.unit_mate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.change_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.identity,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.align_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.full_orbits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.exact_orbits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.samples_all,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.reach_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.marked_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.interpreter_orbits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Directed.readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.numeral_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.mark_norms,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ratio_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.code_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.zero_limit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.no_negative_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.scalar_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.scalar_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.axis_pair_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.represented_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.sum_diagonals,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.step_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.column_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.column_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.diagonals_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.diagonal_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.reached_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.reached_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.reached_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.column_complete,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.column_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.marked_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.numeral_mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.marked_column_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.restrict_orbits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.marked_orbit_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.orbit_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.marked_orbit_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.decoded_kernel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.orbit_samples,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.samples_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.orbit_complete,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.orbit_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.samples_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.fraction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.exact_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_mark_norms,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_scalar_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.shifted_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.one_way,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.two_way,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.read_den,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.read_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.read_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.read_diff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.read_left,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.read_less,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.near_real,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.Bracket.close,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.distribute,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.associate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.interchange,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.permute,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.square_le,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.bounds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.pos,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.width,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.Bracket.ordered_cross,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.Bracket.widen,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.Bracket.near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.even,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.odd,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.parity,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.low,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.high,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.belongs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.reindex,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.coupled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root.constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.norm_input,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.norm_output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.zero_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.unit_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.norm_origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.represented_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.reached_step_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.norm_step_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.reached_sum_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark.step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark.induction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.next,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.induction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_induction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.mark_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.compare,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.solution_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.equations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph.recursion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_equations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_succ,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.probe_multiple,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.probe_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.probe_rows_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.vertical_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.mul_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.probe_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.same_of_probe_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.probe_rows_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.same_translate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.dilation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.dilations,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.probe_addition,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.subtract_probes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.seed_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree.row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree.edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree.pole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree.table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree.sign,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.recognize,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Recognized.again,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.panel_of_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Panel.edge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Panel.hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Panel.reciprocal_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.drawing_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.drawing_arithmetic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.hermitian,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.vertical_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.slice,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.seedBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.seedBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.seedBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.seedBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runSeeds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_seeds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.selected_seeds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.return_seeds,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.signed_selection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.axis_marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.freshness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.readable_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.readable_powers,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Writing.frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Writing.inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.writing_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Writing.restored,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.written_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Written.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Trace.value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Trace.site,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Site.next,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.site_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.site_iff_expr,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Site.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Site.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.traced_iff_interpreter,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_iff_traced,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_of_site_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.interpreter,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Interpreter.machine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.shift_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Expr.value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Expr.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.interpreter_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_iff_interpreter,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.keep_plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.keep_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel.keep_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.component_ok,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Machine.read_ok,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_of_machine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.uniform_iff_shift]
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.RecGraph,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.denom,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.NoReturn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Clear,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.NegativeEdges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.TableEdges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.SignAt,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Recompute,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Interpreter]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.InitialTable] true
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-projective-closure/kernel-replay.json" report.pretty
