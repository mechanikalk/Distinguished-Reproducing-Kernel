import NativeBasisDual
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.drawing_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.opposite_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.times_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.imag_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.imag_term,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.real_plus_skew,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.imag_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.cyclic_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.cyclic_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.cyclic_squares,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.motion_pole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.turn_of_motion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Control.parameter,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.select_limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.SelectedLimits.all_limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.steady,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.still_live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.square_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.cyclic_ball,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.fresh,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.still_printed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.still_fast,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.separated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Turning.basic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Full.intrinsic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Intrinsic.full,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Intrinsic.turning,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Intrinsic.basic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.origin_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.spread_radius,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.reading_radius,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.same_radius,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.turn_of_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.equal_of_motion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.radius_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.turning,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.basic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.grid_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.norm_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.norm_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.norm_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.sum_norms,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.radial_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.step_of_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.represented_diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.clean_of_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.clean_of_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.quad,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.spr,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.two_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.triple,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.no_loops,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.all_matches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.column_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.centered_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.both_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.derive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.from_column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.direct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.lift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.ProjectiveTable.bootstrap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.combine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Table.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.CenteredTable.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.CenteredTable.projective]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.later_order,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.fast_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.end_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.positive_code,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.ball_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.turning,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.drawing_comm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.frame,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.number,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.unit_number,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.positive_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.mark_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.positive_mark_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.positive_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.literal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.signed_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.opposite_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.lit_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.int_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.times_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.imag_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.imag_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.clear_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.clear_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.all_radii,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.column_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.read_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.sum_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.mate_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.compile_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.compile_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.print_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.visits_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.point_finish,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Intrinsic.point_limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Intrinsic.inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.intrinsic_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.rows_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.full_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.centered_reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.numeral_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.numeral_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.read_natural,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.read_neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.read_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.read_sub,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.read_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.drop_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.literal_of,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.index_of,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.CenteredTable.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.exact_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.unit_den,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.imag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.numeral,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.signed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.imaginary,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.numerator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Encoding.fraction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.complete,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.view_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Words.mate_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Words.add_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Words.multiple_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Words.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Words.scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Words.component_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.expr_of_view,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.mate_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.mate_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.shift_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.shift_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.expr_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.expr_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.expr_radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.mark_iff_numeral,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.later_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.order_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.trace_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.square_mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.pair_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.polar_multiply,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.match_all,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.measured_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.transfer_reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.feedback,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.recognition,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.motion_of_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.literal_positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.ratio_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.square_norm_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.NearProof.scaled_less,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.NearProof.gap_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.NearProof.inside_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.view_near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.NearProof.scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.mark_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.mark_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.mark_conj,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.zero_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.signed_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.signed_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.signed_opp,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.signed_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.signed_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.signed_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Basic.int_literal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.basis_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.basisBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.basisBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.basisBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.basisBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runBasis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_basis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.selected_basis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.return_basis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_basis_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.sound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.Pair.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.second_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.Pair.equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.Pair.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.Pair.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.Pair.turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.Pair.neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.Pair.mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.unpack,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.imag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sound.inv,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Measured.sparse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.decode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.extend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.reached,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.full,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.tag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.entry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Sparse.unique_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.trace_of_stream,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.stream_of_trace,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.live_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.displays_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.printed_live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.rapid_to_run,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.run_to_rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.checks_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.table_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.whole_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.FullTable.centered,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.centered_dual,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.signed_of_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.single_channel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.basic_of_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.arrival_control,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.control_arrival,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.keep_slices,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.selected_of_three]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Kernel,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Matches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Column,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Centered,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Everywhere,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.RecognizedReading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Checks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.FullTable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.CenteredTable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.ProjectiveTable]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Still,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Separated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Orbit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Visits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Coverage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Emits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Control,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Live,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis.Run] true
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-projective-basis/kernel-replay.json" report.pretty
