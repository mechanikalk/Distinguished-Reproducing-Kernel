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

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .opaqueInfo _ => "opaque"

open Elab Command

private def searchOwner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i]!
  | none => `Search

private def searchJoint := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

private def searchForbidden (n : Name) : Bool :=
  [`Mathlib, `Classical.choice, `Quot.sound, `propext, `sorryAx, `Lean.ofReduceBool,
   `Lean.ofReduceNat, `Concise.ConstructiveScope.derivation, `Concise.ConstructiveScope.complete].any (fun p => p.isPrefixOf (privateToUserName n))

private def searchExcluded (n : Name) : Bool :=
  [`Mathlib, `Drk, `Batteries].any (fun p => p.isPrefixOf n)

/-- Recover the exact statement after the five geometric parameters and
    three hypotheses. We keep every original binder, including its name. -/
private def searchTail (ty : Expr) (family : String) : Except String Expr := do
  let mut tail := ty
  let test := if family == "return" then "rv_return" else "pm_local"
  for label in ["X","Q","e","K","L","h",if family == "return" then "rv" else "loc","u"] do
    let .forallE n domain body _ := tail | throw "short type"
    unless n.toString == label do throw ("unexpected binder " ++ n.toString ++ " for " ++ label)
    if label == "h" || label == "rv" || label == "loc" || label == "u" then
      let expected := if label == "h" then searchJoint ++ `rf_solution
        else if label == "u" then `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        else searchJoint ++ test.toName
      unless domain.isAppOf expected do throw ("unexpected condition " ++ toString (repr domain))
    tail := body
  if tail.hasLooseBVars then throw "geometric parameter in archived statement"
  return tail

private def runSearch (roots : List Name) (blocked : List Name)
    (targets : List (Name × Name × String)) : CommandElabM Unit := do
  let env ← getEnv
  for m in env.header.moduleNames do
    if searchExcluded m then throwError "Excluded source module {m}"
  for (n,_,_) in targets do
    if (env.checked.get.find? n).isSome then throwError "Original proof present {n}"
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut rows := #[]
  let mut byRoot := #[]
  for root in roots do
    let some (.thmInfo th) := env.checked.get.find? root | throwError "Missing theorem {root}"
    unless searchOwner env root == `Search do throwError "Unexpected owner {root}"
    let (_, closure) := ((CollectAxioms.collect root).run env).run {}
    unless closure.axioms.isEmpty do throwError "Axioms in {root}"
    let sig ← liftTermElabM do return (← Meta.ppExpr th.type).pretty 106
    rows := rows.push (Json.mkObj [("name",toJson root.toString),("signature",toJson sig),
      ("axioms",named closure.axioms.toList),("closure_size",toJson closure.visited.toList.length)])
    byRoot := byRoot.push (toJson #[toJson root.toString,named closure.visited.toList])
    for n in closure.visited.toList do
      if input.contains n then continue
      let some c := env.checked.get.find? n | throwError "Missing constant {n}"
      let m := searchOwner env n
      if blocked.contains m || searchExcluded m || searchForbidden n ||
          c.isAxiom || c.isUnsafe || c.isPartial then
        throwError "Rejected {n} from {m}"
      if let .quotInfo _ := c then throwError "Quotient primitive {n}"
      if let .opaqueInfo _ := c then throwError "Opaque {n}"
      input := input.insert n c
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throwError "Expected empty environment"
  let checked ← checkKernel input start
  unless checked.header.moduleNames.isEmpty && checked.header.trustLevel == 0 do
    throwError "Unexpected kernel configuration"
  let mut entries := #[]
  let mut proofs := 0
  for n in input.keys.toArray.qsort Name.lt do
    let c := input[n]!
    let some d := checked.checked.get.find? n | throwError "Not replayed {n}"
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throwError "Constructor {n}"
    | .recInfo a, .recInfo b => unless a == b do throwError "Recursor {n}"
    | .ctorInfo _, _ | .recInfo _, _ => throwError "Wrong kind {n}"
    | _, _ => pure ()
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throwError "Changed constant {n}"
    if let .thmInfo _ := c then proofs := proofs + 1
    entries := entries.push (toJson #[n.toString,(searchOwner env n).toString,kindOf c])
  let mut generated := []
  for (n, c) in checked.constants.toList do
    if !input.contains n then
      match c with
      | .recInfo _ => generated := n :: generated
      | _ => throwError "Unexpected additional declaration {n}"
  unless checked.constants.toList.length == input.size + generated.length do
    throwError "Unexpected kernel size"
  for root in roots do
    let (_, closure) := ((CollectAxioms.collect root).run checked).run {}
    unless closure.axioms.isEmpty do throwError "Replayed axioms {root}"
  let mut comparisons := #[]
  for (historical,alias,expr) in targets do
    let some (.defnInfo a) := checked.checked.get.find? alias | throwError "Missing alias {alias}"
    unless a.levelParams.isEmpty && toString (repr a.value) == expr do
      throwError "Archive mismatch at {historical}"
    for family in ["return","local"] do
      let root := searchJoint ++ ("bs_" ++ family ++ "_" ++ historical.getString!).toName
      let some (.thmInfo th) := checked.checked.get.find? root | throwError "Missing proof {root}"
      let tail ← match searchTail th.type family with
        | .ok value => pure value
        | .error msg => throwError "Unexpected geometric prefix at {root}: {msg}"
      unless th.levelParams == a.levelParams && tail == a.value && toString (repr tail) == expr do
        throwError "Changed historical tail {root}"
      comparisons := comparisons.push (toJson #[historical.toString,alias.toString,root.toString,toString (repr tail)])
  let some (.thmInfo original) := checked.checked.get.find? (searchJoint ++ `bs_return_complete) |
    throwError "Missing control"
  let bad := Declaration.thmDecl {original with name := `SearchNegativeControl, value := mkSort .zero}
  match checked.toKernelEnv.addDeclCore 0 bad none with
  | .ok _ => throwError "Invalid proof accepted"
  | .error _ => IO.println "Corrupted proof rejected"
  let report := Json.mkObj [("rows",Json.arr rows),("entries",Json.arr entries),
    ("closures",Json.arr byRoot),("matches",Json.arr comparisons),
    ("source_imports",named env.header.moduleNames.toList),
    ("imports",toJson checked.header.moduleNames.size),("trust",toJson checked.header.trustLevel.toNat),
    ("declarations",toJson input.size),("proofs",toJson proofs),("generated",named generated),
    ("checked",toJson checked.constants.toList.length)]
  IO.println ("SEARCH_REPORT " ++ report.compress)
