import NativeAxisSolution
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
  let axis := `Concise.NativeIncidenceDiagram.LocalBook.Axis
  let direct := (["Cell.fresh", "Cell.increases", "Cell.last", "Cell.mark", "Cell.single", "Earlier.left",
      "Earlier.ne", "Earlier.next", "Earlier.previous", "Earlier.right", "Earlier.trans",
      "Earlier.translate", "Equations.graph", "Equations.unique_iff", "ExactPoint.join",
      "ExactPoint.next", "ExactPoint.origin", "Internal.solution",
      "Machine.canonical_system", "Machine.endless_iff", "Machine.fixed",
      "Machine.located_radial", "Machine.no_endless", "Machine.outside_axis",
      "Machine.return_cycle", "Machine.return_endless", "Machine.return_predecessor",
      "Machine.rival_disagrees", "Machine.rival_system", "Machine.termination_iff",
      "Machine.transfer_accept", "Machine.transfer_hit", "Machine.transfer_locate",
      "Machine.transfer_ready", "Machine.transfer_run", "Machine.unique",
      "Machine.uniqueness_iff", "Manual.cover", "Manual.output", "Manual.premises",
      "Mark.add", "Mark.cases", "Mark.induction", "Mark.mul", "Mark.nonzero", "Mark.radial",
      "Mark.step", "Mark.strong", "Mark.unit", "Mark.zero", "MarkPower.add",
      "MarkPower.first", "MarkPower.next_iff", "MarkPower.radial", "MarkPower.solution_iff",
      "MarkPower.value", "MarkPower.zero_iff", "Prefix.data", "Prefix.exists",
      "Ready.weaken", "RecGraph.cases", "RecGraph.equations", "RecGraph.induction",
      "RecGraph.mark", "RecGraph.next", "RecGraph.next_iff", "RecGraph.recursion",
      "RecGraph.solution_iff", "RecGraph.value", "RecGraph.zero", "RecGraph.zero_iff",
      "Repairs.conclusion", "Rooted.all_inputs", "Rooted.equivalent", "Rooted.inhabited_iff",
      "Rooted.support_iff", "Rooted.unique", "RuleAt.mark", "Run.at_cell", "Run.at_empty",
      "Run.cases", "Run.extends", "Run.join", "Run.preserves", "Run.step", "Run.stop",
      "Run.tape", "Run.weaken", "Support.models", "Word.cases", "Word.empty",
      "Word.induction", "Word.mark", "Word.push", "WordEquation.contains",
      "WordEquation.finite", "WordEquation.inhabited", "WordEquation.marked", "accept_cell",
      "accept_empty", "accepted_output", "arithmetic", "arithmetic_iff", "arithmetic_values",
      "blank_iff", "blank_of_return", "boundary", "cell_exists", "cell_injective",
      "complete", "earlier_step", "empty_support", "equal_domain", "equal_high",
      "equal_iff_direct", "equal_inputs", "equal_read", "equal_row_iff", "equal_total",
      "equal_unique", "frame_iff", "gather", "hit_cell", "hit_empty", "hit_locate",
      "hit_mark", "initial_direct", "initial_rooted", "initial_support_iff", "internal",
      "internal_iff", "intrinsic", "laws", "local_repair", "locate_hit", "lookup_collision",
      "lookup_iff", "lookup_probe_iff", "lookup_unique", "mark_compare",
      "no_return_iff_cells", "no_return_iff_empty", "no_return_iff_equations",
      "no_return_iff_recursion", "no_return_iff_unit", "no_return_iff_unit_equations",
      "no_return_iff_values", "plus_equations", "plus_mark", "plus_rec", "prefix_earlier",
      "prefix_missing", "preserve", "proper_direct", "reached_closed", "ready_holds",
      "ready_iff", "reinsert", "return_cell", "return_verification", "sound", "square_gap",
      "support_repair", "supported_table", "times_equations", "times_mark", "times_rec",
      "unit_return", "word_equation", "word_equation_iff", "word_fixed", "word_unique"] : List String).map (fun suffix => axis ++ suffix.toName)
  let other := (["Mark.numeral", "Mark.of_numeral", "Readable.frame", "Readable.fresh", "Serial.make",
      "Serial.mark", "Serial.member", "Serial.read", "Serial.single", "Serial.unique",
      "Serial.word", "Solution.frame", "Solution.repairs", "Solution.replay",
      "Solution.unique", "Solution.values", "Statement.extra", "Statement.read",
      "accepts_iff", "book", "book_manual", "book_single", "book_unique", "checker_at",
      "compare", "entails_iff", "entry_iff", "entry_output", "equal_iff", "feedback", "fold",
      "from_inputs", "from_pressure", "hit_iff", "holds_iff", "includes_test", "initial_iff",
      "initial_proper", "initial_unique", "inputs_iff", "layout_iff", "lift_iff",
      "listed_test", "locate_count", "locate_iff", "no_alias", "no_late_alias", "no_return",
      "num_single", "number", "numeral_iff", "one_statement", "original_at", "pack",
      "pack_single", "pack_tape", "pack_unique", "prefix_iff", "prior_frame", "read_manual",
      "read_tape", "readable_iff", "redirect_origin", "replay_iff", "return_reading", "row",
      "row_single", "row_unique", "rule_at_iff", "solution_iff", "solution_projects",
      "statement_at", "statement_iff", "statement_lift", "successful", "support_congr",
      "support_iff", "support_mark", "support_nonempty_iff", "support_unique",
      "support_values", "supported_iff", "writable_boundary", "writable_iff"] : List String).map (fun suffix => axis ++ suffix.toName)
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-axis-script/kernel-replay.json" report.pretty
