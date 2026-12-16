/- Replace each use of quotient soundness or propositional extensionality by a proof
   variable, then abstract over the variables in declarations that use
   them. Preserve opaque constants as opaque. -/
private def threadName (n : Name) := `Conditional ++ n
private abbrev Rule := Option Level
private def Rule.constant : Rule → Expr
  | none => mkConst `propext
  | some u => mkConst `Quot.sound [u]
private def Rule.domain (l : Rule) (src : Environment) : Expr :=
  let e := l.constant
  ((src.checked.get.find? e.constName!).get!).instantiateTypeLevelParams e.constLevels!
private def Rule.subst (l : Rule) (ns : List Name) (us : List Level) : Rule :=
  l.map (fun u => u.instantiateParams ns us)
private def Rule.display : Rule → String
  | none => "propext"
  | some u => toString u

private def bound (u : Rule) := mkFVar ⟨Name.mkSimple ("_rule_" ++ toString (repr u))⟩

private def passProofs (src : Environment) (known : Std.HashMap Name (List Rule))
    (e : Expr) : Expr :=
  e.replace fun p => do
    let .const n us := p | none
    if n == `Quot.sound then return bound (some us.head!)
    if n == `propext then return bound none
    let some ls := known[n]? | none
    if ls.isEmpty then none else
      let c := (src.checked.get.find? n).get!
      return mkAppN (mkConst (threadName n) us)
        (ls.map (fun l => bound (l.subst c.levelParams us))).toArray

private def closeProofs (src : Environment) (ls : List Rule) (e : Expr) (body : Bool) : Expr :=
  ls.foldr (fun l t =>
    let ty := l.domain src
    let b := t.abstract #[bound l]
    let binder := if l.isSome then `sound else `propExt
    if body then mkLambda binder .default ty b else mkForall binder .default ty b) e

private def withRules (src : Environment) (known : Std.HashMap Name (List Rule))
    (c : ConstantInfo) : IO (ConstantInfo × List Rule) := do

  let acc ← IO.mkRef (#[] : Array Rule)
  for e in [c.type] ++ (c.value? true).toList do
    e.forEach fun k => do
      let .const p us := k | return
      if p != `Quot.sound && p != `propext && (known[p]?.getD []).isEmpty then return
      let params := ((src.checked.get.find? p).get!).levelParams
      let inputs := if p == `Quot.sound then us.map some else if p == `propext then [none] else
        known[p]!.map (fun u => u.subst params us)
      for l in inputs do
        unless (← acc.get).contains l do acc.modify fun xs => xs.push l
  let ls ← acc.get
  if ls.isEmpty then return (c,[])
  let name := threadName c.name
  let type := closeProofs src ls.toList (passProofs src known c.type) false
  let value := closeProofs src ls.toList (passProofs src known (c.value? true).get!) true
  let t ← match c with
    | .thmInfo v => pure (ConstantInfo.thmInfo { v with name, type, value })
    | .defnInfo v => pure (.defnInfo { v with name, type, value, all := [name] })
    | .opaqueInfo v => pure (.opaqueInfo { v with name, type, value, all := [name] })
    | _ => throw (IO.userError s!"Unsupported dependent constant {name}")
  return (t,ls.toList)

private def pullRules (src : Environment) (base : Environment)
    (entries : Array Name) (fixes : List (Name × Name)) :
    IO (Std.HashMap Name ConstantInfo × Std.HashMap Name (List Rule) × Array Json × Std.HashMap Name ConstantInfo) := do
  let mut todo := entries
  let mut raw : Std.HashMap Name ConstantInfo := {}
  let mut known : Std.HashMap Name (List Rule) := {}
  let mut paths : Std.HashMap Name (List Name) := {}
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    if (base.checked.get.find? n).isSome || raw.contains n || n == `Quot.sound || n == `propext then continue
    let some cc := src.checked.get.find? n | throw (IO.userError s!"Missing {n}")
    let c ← match fixes.lookup n with
      | none => pure cc
      | some m => do
        let .thmInfo v := cc | throw (IO.userError s!"Wrong replacement {n}")
        let some helper := src.checked.get.find? m | throw (IO.userError s!"No helper {m}")
        unless helper.type == v.type && helper.levelParams == v.levelParams do
          throw (IO.userError s!"Helper mismatch {n}")
        pure (.thmInfo {v with value := mkConst m (v.levelParams.map Level.param)})
    for dep in c.getUsedConstantsAsSet.toList do
      if !paths.contains dep then paths := paths.insert dep (n :: paths[n]?.getD [])
    if c.isAxiom || c.isUnsafe || c.isPartial then throw (IO.userError s!"Excluded {n} along {paths[n]?.getD []}")
    raw := raw.insert n c
    todo := todo ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then todo := todo ++ v.all.toArray ++ v.ctors.toArray
  -- The unaffected inductive packages may have mutual references.
  let mut affected : NameSet := (({} : NameSet).insert `Quot.sound).insert `propext
  let mut changed := true
  while changed do
    changed := false
    for (n,c) in raw.toList do
      if !affected.contains n && c.getUsedConstantsAsSet.toList.any affected.contains then
        affected := affected.insert n
        changed := true
  let mut result := {}
  let mut more := raw.toList.toArray
  let mut records := #[]
  while !more.isEmpty do
    let mut next := #[]
    for (n,c) in more do
      if c.getUsedConstantsAsSet.toList.any (fun m => raw.contains m && affected.contains m && !known.contains m) then
        next := next.push (n,c)
        continue
      let (w,us) ← withRules src known c
      known := known.insert n us
      result := Std.HashMap.insert result w.name w
      records := records.push (toJson (#[n.toString,w.name.toString,kindOf c] ++
        (us.map Rule.display).toArray))
    if more.size == next.size then throw (IO.userError s!"Cycle {next[0]!.1}")
    more := next
  return (result,known,records,raw)

/-- Instantiate every new proof binder at its recorded level. Undo only
    the generated applications to those same arguments. -/
private def undoRules (src : Environment) (known : Std.HashMap Name (List Rule))
    (ls : List Rule) (e : Expr) (body : Bool) : IO Expr := do
  let mut t := e
  for l in ls do
    unless (if body then t.isLambda else t.isForall) &&
        t.bindingDomain! == l.domain src do
      throw (IO.userError "Wrong parameter while restoring a declaration")
    t := t.bindingBody!.instantiate1 l.constant
  return t.replace fun x => do
    let .const n us := x.getAppFn | none
    unless (`Conditional).isPrefixOf n do none
    let old := n.replacePrefix `Conditional Name.anonymous
    let some inputs := known[old]? | none
    unless !inputs.isEmpty && inputs.length == x.getAppNumArgs do none
    let c := (src.checked.get.find? old).get!
    let args := (inputs.map fun u =>
      (u.subst c.levelParams us).constant).toArray
    unless x.getAppArgs == args do none
    return mkConst old us

private def roundTrip (src : Environment) (known : Std.HashMap Name (List Rule))
    (before after : Std.HashMap Name ConstantInfo) : IO Unit := do
  for (n,c) in before.toList do
    let us := known[n]!
    if us.isEmpty then continue
    let v := after[threadName n]!
    unless v.levelParams == c.levelParams && kindOf v == kindOf c &&
        (← undoRules src known us v.type false) == c.type &&
        (← undoRules src known us (v.value? true).get! true) == (c.value? true).get! do
      throw (IO.userError s!"Failed to restore {n}")
