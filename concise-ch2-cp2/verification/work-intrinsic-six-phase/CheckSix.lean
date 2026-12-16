import Lean

/- Read locally generated data without importing the source project.
   Recheck every declaration from an empty trust-zero environment.
   Run only on the hash-verified angular files for this Lean version. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean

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

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .opaqueInfo _ => "opaque"


def main (args : List String) : IO Unit := do
  let negative := args.length == 2 && args[1]? == some "--negative"
  let file :: _ := args | throw (IO.userError "Expected a proof archive")
  unless args.length == 1 || negative do throw (IO.userError "Unexpected argument")
  let (data,_) ← readModuleData file
  unless data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      data.constNames == data.constants.map ConstantInfo.name do
    throw (IO.userError "Unexpected module content")
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  for c in data.constants do
    if c.isAxiom || c.isUnsafe || c.isPartial || c.name == `sorryAx || input.contains c.name then
      throw (IO.userError s!"Rejected {c.name}")
    if let .quotInfo _ := c then throw (IO.userError "Quotient primitive")
    if let .thmInfo _ := c then proofs := proofs+1
    input := input.insert c.name c
  let roots : Array Name := #[
    `Concise.ClaudeModel.SixPhase.positive_sample,
    `Concise.ClaudeModel.SixPhase.avg_eq,
    `Concise.ClaudeModel.SixPhase.support,
    `Concise.ClaudeModel.SixPhase.avg_add,
    `Concise.ClaudeModel.SixPhase.avg_left,
    `Concise.ClaudeModel.SixPhase.avg_right,
    `Concise.ClaudeModel.SixPhase.avg_const,
    `Concise.ClaudeModel.SixPhase.collect,
    `Concise.ClaudeModel.SixPhase.parameters,
    `Concise.ClaudeModel.SixPhase.phase_weight,
    `Concise.ClaudeModel.SixPhase.norm_numerator,
    `Concise.ClaudeModel.SixPhase.numerator_sum,
    `Concise.ClaudeModel.SixPhase.weights,
    `Concise.ClaudeModel.SixPhase.combine_pairs,
    `Concise.ClaudeModel.SixPhase.ph1,
    `Concise.ClaudeModel.SixPhase.ph2,
    `Concise.ClaudeModel.SixPhase.ph3,
    `Concise.ClaudeModel.SixPhase.sixLr_pos,
    `Concise.ClaudeModel.SixPhase.nodes,
    `Concise.ClaudeModel.SixPhase.sixevS01,
    `Concise.ClaudeModel.SixPhase.sixevS02,
    `Concise.ClaudeModel.SixPhase.sixevS12,
    `Concise.ClaudeModel.SixPhase.sixevS012,
    `Concise.ClaudeModel.SixPhase.sixM6_value,
    `Concise.ClaudeModel.SixPhase.sixLr_reproduces,
    `Concise.ClaudeModel.SixPhase.positive,
    `Concise.ClaudeModel.SixPhase.reproduce,
    `Concise.ClaudeModel.SixPhase.table,
    `Concise.FieldModel.separated,
    `Concise.FieldModel.six_counterexample,
    `Concise.ClaudeModel.SixPhase.three_impossible,
    `Concise.ClaudeModel.SixPhase.quartic_nodes,
    `Concise.ClaudeModel.SixPhase.shift_quartic,
    `Concise.ClaudeModel.SixPhase.shift_cubic,
    `Concise.ClaudeModel.SixPhase.shift_square,
    `Concise.ClaudeModel.SixPhase.conjugate_moment,
    `Concise.ClaudeModel.SixPhase.common_fourth,
    `Concise.ClaudeModel.SixPhase.fourth_alternative,
    `Concise.ClaudeModel.SixPhase.four_root,
    `Concise.ClaudeModel.SixPhase.extract,
    `Concise.ClaudeModel.SixPhase.too_short,
    `Concise.ClaudeModel.SixPhase.four_of_phase,
    `Concise.FieldModel.four_phase,
    `Concise.FieldModel.four_products_iff,
    `Concise.FieldModel.four_table,
    `Concise.FieldModel.four_datum,
    `Concise.FieldModel.four_average,
    `Concise.FieldModel.four_examples,
    `Concise.FieldModel.six_vs_four,
    `Concise.FieldModel.recorded_four,
    `Concise.ClaudeModel.SixPhase.support_fourth,
    `Concise.ClaudeModel.SixPhase.uniform_transfer,
    `Concise.ClaudeModel.SixPhase.uniform_rotate,
    `Concise.ClaudeModel.SixPhase.uniform_distinct,
    `Concise.ClaudeModel.SixPhase.uniform_zero,
    `Concise.ClaudeModel.SixPhase.uniform_first,
    `Concise.ClaudeModel.SixPhase.uniform_weights,
    `Concise.ClaudeModel.SixPhase.square_cases,
    `Concise.ClaudeModel.SixPhase.fourth_cases,
    `Concise.ClaudeModel.SixPhase.cyclic_step,
    `Concise.ClaudeModel.SixPhase.minimal_orbit]
  for name in roots do
    let some (.thmInfo _) := input[name]? | throw (IO.userError s!"Missing extension theorem {name}")
  -- The negative control replaces just the proof of the counterexample by Prop in memory. An ordinary replay leaves it untouched.
  if negative then
    let key := `Concise.FieldModel.six_vs_four
    let some (.thmInfo original) := input[key]? | throw (IO.userError "Missing control")
    input := input.insert key (.thmInfo {original with value := mkSort .zero})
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
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Changed constant {n}")

  unless checked.constants.toList.length == input.size do
    throw (IO.userError "Unexpected final kernel size")
  IO.println s!"Checked {input.size} declarations including {proofs} proofs with no imports, no axioms and trust level zero"
  -- Rebuild the receipts from the checked archive independently in each pass.
  for early in [false, true] do
    let mut recorded : List Name := []
    let mut universal : List Name := []
    let mut k := checked.toKernelEnv
    let rule := if early then `Concise.FieldModel.early_constructed else `Concise.FieldModel.verify_proof
    let some (.thmInfo rv) := k.find? rule | throw (IO.userError "Missing recording theorem")
    unless rv.levelParams.isEmpty do throw (IO.userError "Polymorphic recording theorem")
    let bit := if early then `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Early else `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
    let full := if early then `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.record_early else `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.record
    let some (.thmInfo sv) := k.find? full | throw (IO.userError "Bad solution rule")
    unless sv.levelParams.isEmpty do throw (IO.userError "Polymorphic solution rule")
    let mut idx := 0
    for n in input.keys.toArray.qsort Name.lt do
      let some (.thmInfo v) := k.find? n | continue
      let arg := mkConst n (v.levelParams.map Level.param)
      let value := mkApp2 (mkConst rule) v.type arg
      let applied := rv.type.bindingBody!.instantiate1 v.type
      let ty := applied.bindingBody!.instantiate1 arg
      unless ty.isAppOfArity bit 3 && ty.appArg! == v.type &&
          ty.appFn!.appArg!.isConstOf `Concise.FieldModel.constructedTable do
        throw (IO.userError s!"Unexpected membership type for {n}")
      let name := Name.num `SixChecked.membership idx
      let decl : Declaration := .thmDecl {name, levelParams := v.levelParams, type := ty, value}
      match k.addDeclCore 0 decl none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      recorded := n :: recorded
      let model := if early then `Concise.FieldModel.early_complex else `Concise.FieldModel.record_temperature
      let some (.thmInfo mv) := k.find? model | throw (IO.userError "Missing model rule")
      let mt := (mv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      unless mt.isAppOfArity bit 3 && mt.appArg! == v.type &&
          mt.appFn!.appArg!.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries 2 &&
          mt.appFn!.appArg!.appArg!.isAppOfArity `Concise.FieldModel.compactPoint 2 do
        throw (IO.userError s!"Incorrect model table for {n}")
      let note : Declaration := .thmDecl {
        name := Name.num `SixChecked.complex idx
        levelParams := v.levelParams, type := mt, value := mkApp2 (mkConst model) v.type arg }
      match k.addDeclCore 0 note none with
      | .ok after => k := after
      | .error _ => throw (IO.userError s!"Model recording rejected for {n}")
      -- Instantiate the result for every table passing WholeComparison.
      -- The proof argument is the original theorem, never its fixed-table receipt.
      let sol := (sv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      let mut body := sol
      for i in [:3] do
        unless body.isForall do throw (IO.userError s!"Missing solution binder for {n}")
        if i == 2 then
          unless body.bindingDomain!.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison 2 &&
              body.bindingDomain!.appArg! == mkBVar 0 do
            throw (IO.userError "Unexpected universal premise")
        body := body.bindingBody!
      unless body.isAppOfArity bit 3 && body.appArg! == v.type &&
          body.appFn!.appArg! == mkBVar 1 && body.appFn!.appFn!.appArg! == mkBVar 2 do
        throw (IO.userError s!"Incorrect solution attribution for {n}")
      let check : Declaration := .thmDecl {
        name := Name.num `SixChecked.everyRealization idx
        levelParams := v.levelParams
        type := sol
        value := mkApp2 (mkConst full) v.type arg }
      match k.addDeclCore 0 check none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Universal recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      universal := n :: universal
      idx := idx + 1
    unless recorded.length == proofs && roots.all (fun n => recorded.contains n) do
      throw (IO.userError "Missing theorem membership")
    unless universal == recorded do throw (IO.userError "Unequal membership scopes")
    unless k.constants.toList.length == checked.constants.toList.length + 2 * recorded.length + universal.length do
      throw (IO.userError "Unexpected post-recording kernel size")
    let scope := if early then "first-step and all radial fixed-state" else "verified-bit"
    IO.println s!"Verified {recorded.length} {scope} memberships each on the constructed table, on the countable complex model and universally under WholeComparison"
