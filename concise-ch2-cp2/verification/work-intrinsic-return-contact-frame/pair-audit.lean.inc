
  -- Check both original tables together, at independently quantified depths.
  -- Reuse only the empty-start reconstruction, including for cf_register itself.
  let mut pairEnv := checked.toKernelEnv
  let pairRule := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.cf_register
  let pred := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rf_solution
  let recAt := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.fold_record
  let some (.thmInfo reg) := pairEnv.find? pairRule | throwError "No paired recording rule"
  unless reg.levelParams.isEmpty do throwError "Unexpected universes on paired rule"
  let mut pairs : List Name := []
  let mut idx := 0
  for n in input.keys.toArray.qsort Name.lt do
    let some (.thmInfo v) := pairEnv.find? n | continue
    let arg := mkConst n (v.levelParams.map Level.param)
    let ty := (reg.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
    let mut body := ty
    for i in [:8] do
      unless body.isForall do throwError s!"Missing paired recording binder for {n}"
      if i == 5 then
        let domain := mkAppN (mkConst pred) #[mkBVar 4, mkBVar 3, mkBVar 2, mkBVar 1, mkBVar 0]
        unless body.bindingDomain! == domain do throwError s!"Wrong solution premise for {n}"
      if i >= 6 then
        unless body.bindingDomain!.isConstOf `Nat do throwError s!"Missing paired depth for {n}"
      body := body.bindingBody!
    let inner := mkApp4 (mkConst recAt) (mkBVar 7) (mkBVar 3) (mkBVar 0) v.type
    let target := mkApp4 (mkConst recAt) (mkBVar 7) (mkBVar 4) (mkBVar 1) inner
    unless body == target do throwError s!"Wrong faces, depths or original proposition at {n}"
    let decl : Declaration := .thmDecl {
      name := Name.num `FrameChecked.both idx
      levelParams := v.levelParams
      type := ty
      value := mkApp2 (mkConst pairRule) v.type arg }
    match pairEnv.addDeclCore 0 decl none with
    | .ok after => pairEnv := after
    | .error ex => throwError s!"Paired recording rejected at {n}: {← ex.toMessageData {} |>.toString}"
    pairs := n :: pairs
    idx := idx + 1
  unless idx == allProofs && pairs.contains pairRule &&
      pairEnv.constants.toList.length == checked.constants.toList.length + idx do
    throwError "Incomplete paired recording"
  IO.println s!"Verified {idx} paired memberships under rf_solution for all n and m"
  IO.println ("PAIR_NAMES " ++ (named pairs).compress)
