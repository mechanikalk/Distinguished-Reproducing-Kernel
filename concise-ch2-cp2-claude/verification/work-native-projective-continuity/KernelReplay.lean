import NativeContinuityDual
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ball_from,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ball_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ball_to,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ball_reverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.finite_near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.settled_separated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.param_sample_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pass_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.intersection_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.bound_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.bound_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.bound_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.bound_quarter,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.finite_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ratio_pair_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ratio_pair_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ratio_pair_real,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ratio_pair_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ratio_pair_mate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.site_ratio_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.site_finite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.expr_finite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.mate_factor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ratio_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.ratio_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.settled_filled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.filled_settled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.feedback_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.fixed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.feedback_basis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.graph_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pass_inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.intersection_of_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.close_three,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.end_of_intersection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.intersection_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.reverse_imag,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.reverse_expr,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.orient_printed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.printed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.run_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.control_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.orient_visits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.coverage_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.finish_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.orient_uniqueness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.orient_limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.orient_limits_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.finite_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.param_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.param_finite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.star_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pass_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pass_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pass_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_mark_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_mark_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_inv,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_div,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_half,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_mark_rep,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pos_rep,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.still_source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.still_common,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.still_offset,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.separated_of_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.probe_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.preserves_probe,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.local_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.close_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.add_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.mul_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.radius_positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.radius_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.radius_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.radius_extend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.radius_cofinal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.radius_near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.radius_fast,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.reproducing_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.generator_basis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.generator_reading,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.generator_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.generator_action,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.basis_all,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Reproducing.output,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.reproduction_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.settled_point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.settled_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.cover_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.cover_generator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.on_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.range_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_mark_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_div_pos,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_pos_gap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_mixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_opp_flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_opp_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_pos_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_mul_pos,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sr_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.skew_norm_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.mirror_skew,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.skew_quotient,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.skew_match,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.balance_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.balance_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pass_slice,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.limits_of_finish,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.limit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.unique_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.table_limit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.limits_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.generator_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.source_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.run_intersection,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.realized_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.stable_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.probe_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.stable_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.settled_stable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.panel_limits_one_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.limits_one_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.still_ball,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.still_end_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.separated_of_still,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.separated_iff_still,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.still_of_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.separated_of_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.norm_parallelogram,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.sum_estimate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.opposite_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.bound_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.bound_opp,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.star_ball,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_live_term,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_sample_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_end_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.control_star_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_radial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.map_ball,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.now,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.follow,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.both_tails,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.tail_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.take_sample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.at_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.control_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.close_chain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.endpoint_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.unique_end,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.close_add]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.supported_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Reproducing.solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.exact_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.continuity_report,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.continuityBook_justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.continuityBook_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.continuityBook_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.continuityBook_read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.runContinuity,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.supported_continuity,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.continuity_agreement]
  let base := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Finite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Small,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Separated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.OneEnd,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Finish,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Tail,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.SignedRatio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.RatioPair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.reverseExpr,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.PreservesTwo,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.PreservesThree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Common]
  let preliminary ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Radius,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Intersects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Retains,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Generator,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Balance] true
  let streams ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Source,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Realized,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Settled,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Cover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Filled] true
  let state ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Reproducing] true
  let localLaws ← verifyFamily env [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.probe_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.stable_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.pass_slice]
  let definitions ← verifyFamily env base true
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("initial", preliminary), ("signals", streams), ("whole", state),
    ("probe", localLaws), ("definitions", definitions), ("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-projective-continuity/kernel-replay.json" report.pretty
