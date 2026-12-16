import Lean

/- Read locally generated data without importing the source project.
   Recheck every declaration from an empty trust-zero environment.
   Run only on the hash-verified growth files for this Lean version. -/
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


/- Compare every project constant reachable from the input formula.
   Datum is read as data and contributes no declaration to the replay. -/
private def compareDatum (input : Std.HashMap Name ConstantInfo) (file : String) : IO Unit := do
  let (bare, _) ← readModuleData file
  unless bare.imports.size == 1 && bare.imports[0]!.module == `Init do
    throw (IO.userError "Expected only the implicit Init import in Datum")
  let some stated := bare.constants.find? (fun d => d.name == `CriterionStatement)
    | throw (IO.userError "Missing standalone statement")
  let some (.thmInfo actual) := input[`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contact.criterion]?
    | throw (IO.userError "Missing criterion")
  unless stated.value? true == some actual.type do
    throw (IO.userError "Different criterion")
  let mut pending := actual.type.getUsedConstantsAsSet.toList
  let mut seen : NameSet := {}
  let mut project := 0
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := input[n]? | throw (IO.userError s!"Missing input dependency {n}")
    pending := c.getUsedConstantsAsSet.toList ++ pending
    if !(`Concise).isPrefixOf n then continue
    project := project + 1
    let some d := bare.constants.find? (fun d => d.name == n)
      | throw (IO.userError s!"Missing standalone declaration {n}")
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Different formula {n}")
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throw (IO.userError s!"Constructor {n}")
    | .recInfo a, .recInfo b => unless a == b do throw (IO.userError s!"Recursor {n}")
    | .inductInfo a, .inductInfo b =>
      unless a.ctors == b.ctors && a.all == b.all && a.numParams == b.numParams &&
          a.numIndices == b.numIndices do throw (IO.userError s!"Inductive {n}")
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throw (IO.userError s!"Unexpected kind {n}")
  unless project == 108 && seen.toList.length == 122 do
    throw (IO.userError s!"Input dependency count {project}/{seen.toList.length}")

/- Derive the recording rule for the canonical comparison table.
   ∀ P, P → ∀ X e f Q, (Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) → VerifiedBit (Dual Q e true) P.
   The kernel checks recovery of the table before any membership. -/
private def recordAll (checked : Environment) : IO Nat := do
  let mut k := checked.toKernelEnv
  let root := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contact.criterion
  let dual := `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
  let law := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contact.Test
  let bit := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
  let verified := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contact.verified
  let some (.thmInfo c) := k.find? root | throw (IO.userError "Missing criterion")
  let mut bs : Array (Name × Expr) := #[]
  let mut t := c.type
  for _ in [:4] do
    unless t.isForall do throw (IO.userError "Missing criterion binder")
    bs := bs.push (t.bindingName!,t.bindingDomain!)
    t := t.bindingBody!
  unless t.isAppOfArity `Iff 2 && t.appFn!.appArg!.isAppOfArity `And 2 &&
      t.appFn!.appArg!.appFn!.appArg!.isAppOfArity law 4 do
    throw (IO.userError "Unexpected law")
  bs := bs.push (`witness,t.appFn!.appArg!)
  let table := mkApp4 (mkConst dual) (mkBVar 4) (mkBVar 1) (mkBVar 3) (mkConst `Bool.true)
  let iffProof := mkAppN (mkConst verified)
    #[mkBVar 4,mkBVar 1,mkBVar 3,mkBVar 2,mkBVar 0,mkBVar 6]
  let mut proof := mkApp (.proj `Iff 1 iffProof) (mkBVar 5)
  let mut ty := mkApp3 (mkConst bit) (mkBVar 4) table (mkBVar 6)
  let inputs : Array (Name × Expr) := #[(`P,mkSort .zero),(`proof,mkBVar 0)] ++ bs
  for (n,a) in inputs.reverse do
    proof := .lam n a proof .default
    ty := .forallE n a ty .default
  let rule := `LawCheck.record
  let d : Declaration := .thmDecl {name := rule, levelParams := [], type := ty, value := proof}
  match k.addDeclCore 0 d none with
  | .ok next => k := next
  | .error ex => throw (IO.userError s!"Rejected recording rule {← ex.toMessageData {} |>.toString}")
  let mut count := 0
  -- Include the recording rule itself exactly once. Capture the list
  -- before adding its applications, so the check terminates.
  for (n,d) in k.constants.toList do
    let .thmInfo v := d | continue
    let arg := mkConst n (v.levelParams.map Level.param)
    let target := (ty.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
    let mut body := target
    for _ in [:5] do body := body.bindingBody!
    unless body == mkApp3 (mkConst bit) (mkBVar 4) table v.type do
      throw (IO.userError s!"Wrong table or statement for {n}")
    let test : Declaration := .thmDecl {
      name := Name.num `LawCheck.entry count
      levelParams := v.levelParams
      type := target
      value := mkApp2 (mkConst rule) v.type arg }
    match k.addDeclCore 0 test none with
    | .ok next => k := next
    | .error ex => throw (IO.userError s!"Rejected entry for {n}: {← ex.toMessageData {} |>.toString}")
    count := count + 1
  return count

def main (args : List String) : IO Unit := do
  let [file, datum] := args | throw (IO.userError "Expected proof file and compiled Datum")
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
  let root := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contact.select
  let some (.thmInfo _) := input[root]? | throw (IO.userError "Missing selection theorem")
  let roots : Array Name := #[
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.nonnegative,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.increase,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.products,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.evaluate,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.carries,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.stage_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.expands,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.exact_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.least_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.later,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.reaches,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.whole,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.starts,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.proper_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.no_recurrence,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.forced,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.from_contact,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.cube_above,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.rises,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.no_serial,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.separates,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.factors,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.square_injective,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.fourth,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.complete_energy,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.invariant_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.length_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.exists_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.free_length,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal.two_scales,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.charge,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.bill_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.metered,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.exhausts,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.replace,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.test_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.add_label,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.collect,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.finite_next,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.finite_return,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.finite_stages,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.cannot_close,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.universal,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.crosses,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.no_ceiling,
    `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.unbounded_generation]
  for name in roots do
    let some (.thmInfo _) := input[name]? | throw (IO.userError s!"Missing extension theorem {name}")
  compareDatum input datum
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
  let memberships ← recordAll checked
  unless memberships == proofs + 1 do throw (IO.userError "Incomplete recording")
  IO.println s!"Verified {memberships} memberships under the proper incidence test including the recording rule itself"
