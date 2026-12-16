import NativeProfileSolution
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.axis_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.comparison_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rows_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.onto_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTable.rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.two_actions]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_shift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.successor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarMap.plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ratio_real,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.certificate_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_drawn,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.sample_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_lift,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_extend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.family_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.bound_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.sample_at,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_path_limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_path_inverse,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.rapid_path_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Axial.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.origin,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.ray,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.same_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.term,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.window,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.code_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.eval,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.near,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.encoded,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.polar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.covers,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.matches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.preimage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.graph,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Selects.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Selects.bundle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.function_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.same,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.corner,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.grid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.plus,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.opposite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.opposite_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.conjugate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.int_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.link_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.link_neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.link_nat,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.int_link,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.int_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.int_less,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.nat_le,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Preserves.justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Preserves.iterate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.depths_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.AllDepths.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.checks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.checked_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.checked_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.read_back,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.finite_coverage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.loop_iff_obstruction,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.irreflexive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.row_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.metric_iff_stable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.triple_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.anisotropy,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.axis_point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.axis_incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.onto_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.arrivals_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Agreement.points,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.action_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.point_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.map_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.neg_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.incident,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.point,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.clean,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.loop_of_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.loop_iff_path_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.no_loop_iff_path,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.balance_swap,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.balance_cycle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_steps,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_first_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.path_of_balance,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reached_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_times,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_of_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_minus_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.edge_norms,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reached_or_reciprocal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.ratio_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTests.refl,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTests.symm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTests.trans,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polar_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.polar_window_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.zero_rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Compares.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.marks,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.SameTable.compare,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.finite,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.clean_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.row_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.metric_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.comparisons,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.results,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.attach_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.attach_models,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.earlier_stage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Preserves.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.criterion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.criterion_preserved,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Matches.symm,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Matches.trans,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.matches_iff_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Matches.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.matches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unique_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.matches_iff_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.stable_iff_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unique_points,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.no_inverse_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.exact_test,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.same_sample,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.reached_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.norm_image,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.within,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.rapid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.tends,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.arrival,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.family_closed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.replay,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.all_replays,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.fold_back,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.star_tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_axes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.step_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Link.star,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.total,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.scalar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.covers_iff_scalar,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.term_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.term_single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.term_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.map_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.norm_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.window_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.tests_map,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.tests,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Marked.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.unique_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.prefixes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Prefix.agree,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Prefix.extend,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.uniform_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.codes,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.pull,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.Covers.upgrade]
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-profile-comparison/kernel-replay.json" report.pretty
