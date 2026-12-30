  -- A proof that occurs in a conclusion has to be carried with it.
  -- Package that very witness rather than taking another proof as input.
  let carry (n : Name) (matching ctx : Array Slot) (width : Nat) (rt rv : Expr) :
      Elab.Command.CommandElabM (Expr × Expr × Array Json) := do
    let data := ctx.extract 0 width
    let mut packed := #[]
    let mut result := rt
    let mut proof := rv
    if (bindAll true data result).hasFVar then
      -- First bind derived chart facts, then any facts they depend on.
      for j in [width:matching.size] do
        let index := matching.size + width - 1 - j
        let fact := matching[index]!
        let x := mkFVar ⟨Name.num `witness index⟩
        let abstracted := result.replace fun term =>
          if term == fact.x then some x else none
        if abstracted != result then
          let pred := mkLambda fact.nm .default fact.dom (abstracted.abstract #[x])
          proof := mkApp4 (mkConst `Exists.intro [.zero]) fact.dom pred fact.x proof
          result := mkApp2 (mkConst `Exists [.zero]) fact.dom pred
          packed := packed.push (Json.arr #[toJson n.toString,toJson index])
    if (bindAll true data result).hasFVar || (bindAll true ctx proof).hasFVar then
      throwError s!"Unresolved dependent target {n}"
    return (result,proof,packed)
  let faceName := ns ++ `register_contact
  let some (.thmInfo face) := input[faceName]? | throwError "Missing diagonal presentation"
  let (positive,goal) := splitBinders `positive face.type.bindingBody!.bindingDomain!
  let faceData := positive.extract 0 9
  unless goal.getAppFn == mkBVar 0 && goal.getAppArgs == faceData.map (·.x) do
    throwError "Unexpected contact family"
  let mut packed := #[]
  let mut carried := #[]
  let mut extra := #[]
  let mut more := #[]
  for n in input.keys.toArray.qsort Name.lt do
    let some (.thmInfo v) := checked.checked.get.find? n | continue
    let params := (List.range v.levelParams.length).map (Name.num n)
    let us := params.map Level.param
    levels := params ++ levels
    let ty := v.type.instantiateLevelParams v.levelParams us
    let pf := mkConst n us
    whole := whole.push (ty,pf)
    let mut prior := #[]
    if let some (rt,rv,info,used) := specializeFrame matching (width-1) ty pf then
      let (t,v,saved) ← carry n matching ctx width rt rv
      prior := used
      packed := packed ++ saved
      rows := rows.push (Json.arr #[toJson n.toString,info])
      localResults := localResults.push (t,v)
    if let some (rt,rv,info,used) := specializeFrame positive 9 ty pf then
      -- Only a genuine gain in supplied proof arguments merits another application.
      if used.any (fun i => !prior.contains i) then
        let (t,v,saved) ← carry n positive positive 9 rt rv
        carried := carried ++ saved
        more := more.push (Json.arr #[toJson n.toString,info])
        extra := extra.push (t,v)
  unless extra.size > 1 do throwError "Missing applications on contact presentation"
  let (et,ev) := conjunction extra
  unless unpack et ev #[] == extra do throwError "Lost contact statement"
  let family2 := bindAll true faceData et
  let instance2 := bindAll true positive ev
  let mut terms := #[family2,instance2]
  for i in [0,1,2,10,11,22,21] do
    terms := terms.push ctx[i]!.x
  let mut target := face.type
  for arg in terms do
    target := target.bindingBody!.instantiate1 arg
  let proof := mkAppN (mkConst faceName) terms
  if (bindAll true data target).hasFVar || (bindAll true ctx proof).hasFVar then
    throwError "Missing arguments of the contact application"
  localResults := localResults.push (target,proof)
  let faceSlots := positive.map fun slot =>
    let head := match slot.dom.getAppFn.constName? with
      | some name => name.toString
      | none => if slot.dom.isForall then "forall" else if slot.dom.isSort then "sort" else "other"
    Json.arr #[toJson slot.nm.eraseMacroScopes.toString,toJson head]
  let supplement := Json.arr #[Json.arr more,Json.arr carried,Json.arr faceSlots]
  IO.println s!"Constructed {whole.size} statements with {packed.size} dependent witnesses and {more.size} further contact applications"
