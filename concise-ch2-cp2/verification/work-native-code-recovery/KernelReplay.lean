import NativeCodeSolution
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

private def verifyFamily (env : Environment) (roots : List Name) : IO Json := do
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut inds : List Name := []
  for r in roots do
    let some (.thmInfo _) := env.checked.get.find? r
      | throw (IO.userError s!"Not a theorem {r}")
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
  IO.println s!"Replayed {roots.length} proofs from {input.size} declarations, kernel generated {generated.length} additional recursors"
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.two_phases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.coordinate_turn_excluded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SelectedMotion.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_order_four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_invariant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirror_counterexample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_distinct_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.kernel_readback,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measure_readback,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.opaque_readback,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.loses_direction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.drawn_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.constant_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measured_metric]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Readback.restore,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.constant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesKernel.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.kernel_recognition,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.RealizesMeasures.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measure_recognition,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.twice_inj,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.same_group_distinct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.reverse_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.entire_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.infinite_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.joint_obstruction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.fixed_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.basis_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.root,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.drawn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.imag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.sum_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.product_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.of_draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.draw_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.encode_multiplied,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.encoded_iff_multiplied,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.common_denominator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.complete_code,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.drawn_iff_encoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compute_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.find_form_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compute_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compute_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compute_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cadd_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cmul_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cstar_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cinv_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compute_inv,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cinv_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.search_index_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.search_code_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.opposite_twice,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.shifted,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.qAA,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.qAB,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.qBA,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.qBB,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.isolated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.irreflexive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.fork,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.probeA,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.probeB,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.side_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.opposite_radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.origin_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.row_eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.separation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.pencils_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.no_moves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.no_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.no_book,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unique_int,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.transfer,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.equal_pair_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.less_pair_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.numeral_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.numeral_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.natural,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.sub,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairReading.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.zero_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.imaginary,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.numerator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.fraction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.number,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.literal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.encode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.times_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.unit_number,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.denominator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.unit_den,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.imag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.numeral,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CodeDraw.signed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.read_index,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.index_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.sequence_iff_function,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.uniform_iff_function,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.uniform_iff_sequence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.turn_symmetry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.moved,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.generates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.generated_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.natural_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.exact_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.returned,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.distinct,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.changing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.predecessor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.fiber,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.different_tables,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.faithfulness_iff_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.values_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.faithful_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Faithful.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Faithful.four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.metric_iff_faithful,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.at_code,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.normalize,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.At.real,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.At.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.At.mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.At.neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Part.share,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.tag_put,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.put_tag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.point_eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.tag_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.block_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.turn_preserves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.turn_four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.turn_square_ne,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.turn_symmetry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.diag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.turn_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.central,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.pencils_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.no_moves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.no_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.no_book,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.edge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.symmetric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.irreflexive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.isolated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.fork,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.origin_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.row_eq,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.separation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.distinct_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.infinite_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.compact_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.dual_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.compact_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.cubic_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.dual_cubic_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.cubic_symmetry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Many.dual_cubic_symmetry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.natural,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.sub,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.repeat_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.repeat_recovery,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.all_returns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.kernel_steps,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compact_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compact_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.cube_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compact_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.compact_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pair_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.kernel_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.labelled_diagonals,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.labelled_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.labelled_quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.label_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.diagonal_labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measured_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measured_edges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.diagonal_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measurement_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirrored_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirror_reverses,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirror_turn_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirror_obstructs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.no_invariant_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.turn_not_invariant,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.turn_distinct_inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.bridge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PairAction.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.action_of_additive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.turn_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirror_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirror_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.opposite_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.opposite_coordinate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pairing_transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.turn_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.mirror_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.turn_preserves,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.turn_four,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.turn_square_ne,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.turn_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.locate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.phase_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.classify,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.classify_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.pair_complete,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.pair_descent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.natural_iff_rule,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.single_entry_incomplete,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.equality_needs_more,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.phase_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.rotate_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.reflect_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.reflect_twice,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.compact_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.dual_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.Val.eval_injective,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.Val.cube_injective,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.compact_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.cubic_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.dual_cubic_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.classify_cubic,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SignedMatch.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.int_match,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.int_equal_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.int_less_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.nat_le_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.nat_le_external,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.outputs_quick,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.outputs_iff_quick,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_codes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_path_iff_codes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unit_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.other_root,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_additive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_fourth,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_not_two,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_respects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_onto,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_second,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_mirror,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pair_first,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.pair_second,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_coordinates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_iff_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.phase_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.drawn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.At.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.neg_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.onto,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.map_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.difference,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.signed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.denominator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.transport,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.CommonPoint.compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.At.finite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.At.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.lift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.imaginary,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.At.add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.At.scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.At.turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Form.At.mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.twice,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.rigid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.period_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Central.oriented,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.quick_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.quick_iff_rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.quick_congr,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.quick_samples_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.quick_samples_rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.readback,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reversal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.sample_codes_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.encoded_sample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SampleValues.Encoded.realized,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.all_samples,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.all_finite_samples,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.search_codes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.search_triples,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.search_points,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.selected_phase,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.PresentsPhase.selected,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.selects_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.no_finite_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.nine,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.no_relation,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.no_state_book,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.expanded_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.expanded_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.expanded_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.expanded_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.run,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.select_and_recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.kernel_certificate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.measure_certificate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.realization_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.uniform_streams,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Common.encoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.common_iff_code,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.near_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.fast_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.stream_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.common_limit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.get_fill,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.Nine.equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.State.equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.occurs,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.entry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.table_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.complete,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit.relational_completeness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.transfer_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.returns,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.stationary,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.Complete.descent,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.Complete.return_all,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.recode,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.central_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.rule_natural,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Whole.rule_exact]
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-code-recovery/kernel-replay.json" report.pretty
