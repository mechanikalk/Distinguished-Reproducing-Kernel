import Lean

/- Read locally generated data without importing the source project.
   Recheck every declaration from an empty trust-zero environment.
   Run only on the hash-verified binary files for this Lean version. -/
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
  let some (.thmInfo actual) := input[`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Binary.criterion]?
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
  unless project == 110 && seen.toList.length == 124 do
    throw (IO.userError s!"Input dependency count {project}/{seen.toList.length}")

/- Derive the recording rule for the canonical comparison table.
   ∀ P, P → ∀ X e f o Q, Binary.Law Q e f o → VerifiedBit (Dual Q e true) P.
   The kernel checks recovery of the table before any membership. -/
private def recordAll (checked : Environment) : IO Nat := do
  let mut k := checked.toKernelEnv
  let root := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Binary.criterion
  let recover := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Binary.recover
  let prior := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeat.criterion
  let dual := `Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
  let law := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Binary.Law
  let bit := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
  let source := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.source
  let verified := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitSource.verified
  let some (.thmInfo c) := k.find? root | throw (IO.userError "Missing criterion")
  let mut bs : Array (Name × Expr) := #[]
  let mut t := c.type
  for _ in [:5] do
    unless t.isForall do throw (IO.userError "Missing criterion binder")
    bs := bs.push (t.bindingName!,t.bindingDomain!)
    t := t.bindingBody!
  unless t.isAppOfArity `Iff 2 && t.appFn!.appArg!.isAppOfArity law 5 do
    throw (IO.userError "Unexpected law")
  bs := bs.push (`witness,t.appFn!.appArg!)
  let table := mkApp4 (mkConst dual) (mkBVar 5) (mkBVar 1) (mkBVar 4) (mkConst `Bool.true)
  let recovered := mkAppN (mkConst recover)
    #[mkBVar 5,mkBVar 1,mkBVar 4,mkBVar 3,mkBVar 2,mkBVar 0]
  let args := #[mkBVar 5,table,mkBVar 4,mkBVar 3,mkBVar 2]
  let step := mkAppN (mkConst prior) #[mkBVar 5,mkBVar 4,mkBVar 3,mkBVar 2,table]
  let localReturn := Expr.proj `And 0 (mkApp (.proj `Iff 0 step) (.proj `And 1 recovered))
  let src := mkApp (mkAppN (mkConst source) args) localReturn
  let iffProof := mkApp2 (mkAppN (mkConst verified) args) src (mkBVar 7)
  let mut proof := mkApp (.proj `Iff 1 iffProof) (mkBVar 6)
  let mut ty := mkApp3 (mkConst bit) (mkBVar 5) table (mkBVar 7)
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
    for _ in [:6] do body := body.bindingBody!
    unless body == mkApp3 (mkConst bit) (mkBVar 5) table v.type do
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
  let root := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Binary.select
  let some (.thmInfo _) := input[root]? | throw (IO.userError "Missing selection theorem")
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
  IO.println s!"Verified {memberships} memberships under Law including the recording rule itself"
