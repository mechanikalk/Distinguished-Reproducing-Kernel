import Lean

/- Read locally generated data without importing the source project.
   Recheck every declaration from an empty trust-zero environment.
   Run only on the hash-verified release files for this Lean version. -/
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
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.histories,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.enumerated,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.insert,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.reindex,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.gather,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.search,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.no_cycle,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.geometry,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.rises,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.finite_next,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.finite_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.crosses,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.no_ceiling,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.from_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.derive,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.ContactTest.axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.contacts,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.contact_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.from_contacts,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.expands,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.recover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.criterion,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.one_reply,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.reflects,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.record,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.sample_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.finite_of_reports,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.numerator_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.bound_mark_cover,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.bound_mark_reports,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.bound_mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.mark_bound_iff_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.frozen_witness,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.search_of_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.sampled_threshold,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.outside_of_search,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.finite_of_search,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.bound_of_markov,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.bound_iff_markov,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.bound_iff_search,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.threshold_iff_mark,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.threshold_iff_stage,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.threshold_not_not,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.threshold_iff_search,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.paid,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.cutoff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.finite_energy,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.no_floor,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.paths,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.fixed_density,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.lower,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.charges,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.barrier,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.unbounded_length,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.halve,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.price,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.doubles,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.renewable,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.fixed_stops,
    `Concise.FieldModel.complex_mark,
    `Concise.FieldModel.Euclid.mark_bound,
    `Concise.FieldModel.growing_pair,
    `Concise.FieldModel.growing_incomplete,
    `Concise.FieldModel.growing_real,
    `Concise.FieldModel.record_complex,
    `Concise.FieldModel.recorded_growth,
    `Concise.FieldModel.Euclid.all_thresholds,
    `Concise.FieldModel.Euclid.release_energy]
  for name in roots do
    let some (.thmInfo _) := input[name]? | throw (IO.userError s!"Missing extension theorem {name}")
  -- The negative control replaces just the proof of the finite-return
  -- characterization by Prop in memory. An ordinary replay leaves it untouched.
  if negative then
    let key := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.one_reply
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
  let mut recorded : List Name := []
  let mut universal : List Name := []
  do
    let mut k := checked.toKernelEnv
    let rule := `Concise.FieldModel.verify_proof
    let some (.thmInfo rv) := k.find? rule | throw (IO.userError "Missing recording theorem")
    unless rv.levelParams.isEmpty do throw (IO.userError "Polymorphic recording theorem")
    let bit := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
    let full := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.record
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
      let name := Name.num `ReleaseChecked.membership idx
      let decl : Declaration := .thmDecl {name, levelParams := v.levelParams, type := ty, value}
      match k.addDeclCore 0 decl none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      recorded := n :: recorded
      let model := `Concise.FieldModel.record_complex
      let some (.thmInfo mv) := k.find? model | throw (IO.userError "Missing model rule")
      let mt := (mv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      unless mt.isAppOfArity bit 3 && mt.appArg! == v.type &&
          mt.appFn!.appArg!.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries 2 &&
          mt.appFn!.appArg!.appArg!.isAppOfArity `Concise.FieldModel.compactPoint 2 do
        throw (IO.userError s!"Incorrect model table for {n}")
      let note : Declaration := .thmDecl {
        name := Name.num `ReleaseChecked.complex idx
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
        name := Name.num `ReleaseChecked.everyRealization idx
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
    IO.println s!"Verified {recorded.length} memberships each on the constructed table, on the countable complex model and universally under WholeComparison"
