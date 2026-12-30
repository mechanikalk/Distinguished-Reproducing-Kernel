/- Inserted in the pinned audit driver, outside the proof library.
   All proof terms below go to the newly replayed trust-zero kernel. -/
private structure Slot where
  x : Expr
  dom : Expr
  nm : Name
  info : BinderInfo
  deriving Inhabited

private def splitBinders (tag : Name) (t : Expr) : Array Slot × Expr := Id.run do
  let mut body := t
  let mut bs := #[]
  while body.isForall do
    let x := mkFVar ⟨Name.num tag bs.size⟩
    bs := bs.push (⟨x,body.bindingDomain!,body.bindingName!,body.binderInfo⟩ : Slot)
    body := body.bindingBody!.instantiate1 x
  return (bs,body)

private def bindAll (lam : Bool) (bs : Array Slot) (t : Expr) : Expr := Id.run do
  let xs := bs.map (·.x)
  let mut out := t.abstract xs
  for j in [:bs.size] do
    let i := bs.size - 1 - j
    let b := bs[i]!
    let ty := b.dom.abstractRange i xs
    out := if lam then mkLambda b.nm b.info ty out else mkForall b.nm b.info ty out
  return out

private structure MatchFrame where
  src : Array Expr := #[]
  dst : Array Expr := #[]

private def MatchFrame.apply (s : MatchFrame) (t : Expr) : Expr :=
  t.replaceFVars s.src s.dst

/- Match only the literal shape of a frame fact. Distinct data variables
   may not be collapsed. No simplifier, typeclass or proof search. -/
private partial def fit (a b : Expr) (s : MatchFrame) : Option MatchFrame := do
  if a == b then return s
  if a.isFVar && (b.isFVar || b.isAppOfArity
      `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Walk 4 || b.isAppOfArity
      `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Table 4) then
    if s.src.contains a then
      guard (s.apply a == b)
      return s
    guard (!s.dst.contains b)
    return {src := s.src.push a, dst := s.dst.push b}
  if a.isApp && b.isApp then
    return ← fit a.appArg! b.appArg! (← fit a.appFn! b.appFn! s)
  if a.isForall && b.isForall then
    return ← fit a.bindingBody! b.bindingBody! (← fit a.bindingDomain! b.bindingDomain! s)
  none

private def specializeFrame (frame : Array Slot) (nData : Nat) (ty pf : Expr) :
    Option (Expr × Expr × Json) := do
  let (args,target) := splitBinders `argument ty
  let mut s : MatchFrame := {}
  let mut used := #[]
  for j in [nData:frame.size] do
    let f := frame[j]!
    for i in [:args.size] do
      let a := args[i]!
      if s.src.contains a.x then continue
      -- Applications of the bare motions can only use fixed arguments.
      if f.dom.getAppFn.isFVar && s.apply a.dom != f.dom then continue
      if a.dom.getAppFn.constName? != f.dom.getAppFn.constName? then continue
      let some m := fit a.dom f.dom s | continue
      if m.apply a.dom != f.dom then continue
      s := {src := m.src.push a.x, dst := m.dst.push f.x}
      used := used.push (i,j-nData)
      break
  guard (!used.isEmpty)
  let mut rest := #[]
  for a in args do
    unless s.src.contains a.x do
      rest := rest.push {a with dom := s.apply a.dom}
  let rt := bindAll false rest (s.apply target)
  let rv := bindAll true rest (mkAppN pf (args.map (fun a => s.apply a.x)))
  let fixed := (Array.range args.size).filter (fun i => s.src.contains args[i]!.x)
  let mapped := fixed.map fun i =>
    let value := s.apply args[i]!.x
    if value.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Table 4 then frame.size + 1
    else frame.findIdx (fun a => a.x == value)
  return (rt,rv,Json.arr #[toJson fixed,toJson used,toJson mapped])

private def conjunction (leaves : Array (Expr × Expr)) : Expr × Expr := Id.run do
  let mut layer := leaves
  while layer.size > 1 do
    let mut next := #[]
    for j in [:layer.size:2] do
      let (a,pa) := layer[j]!
      if j+1 == layer.size then next := next.push (a,pa)
      else
        let (b,pb) := layer[j+1]!
        next := next.push (mkApp2 (mkConst `And) a b, mkApp4 (mkConst `And.intro) a b pa pb)
    layer := next
  return layer[0]!

/- Check the shape of every node including the order, types and proofs
   of the individual leaves before forming the joint declaration. -/
private partial def unpack (t p : Expr) (out : Array (Expr × Expr)) :
    Array (Expr × Expr) := Id.run do
  if p.isAppOfArity `And.intro 4 && t.isAppOfArity `And 2 then
    let a := t.getAppArgs
    let b := p.getAppArgs
    if a[0]! == b[0]! && a[1]! == b[1]! then
      return unpack a[1]! b[3]! (unpack a[0]! b[2]! out)
  return out.push (t,p)

/- A route is a sequence of left/right projections in the balanced
   conjunction. A final unpaired leaf moves up unchanged. -/
private def rosterRoute (count index : Nat) (h : Expr) : Expr × String := Id.run do
  let mut i := index
  let mut width := count
  let mut route := #[]
  for _ in [:count] do
    if width <= 1 then break
    if i % 2 == 1 || i + 1 < width then route := route.push (i % 2)
    i := i / 2
    width := (width + 1) / 2
  let mut out := h
  let mut bits := ""
  for side in route.reverse do
    out := mkProj `And side out
    bits := bits ++ (if side == 0 then "0" else "1")
  return (out,bits)

/- Reconstruct the proofs from ONE bound argument. Test the exact paths
   against the actual constructor tree, including leaves of conjunction
   type. No original proof constant may occur in the translated body. -/
private def projectRoster (input : Pool) (whole : Array (Expr × Expr))
    (z p certified : Expr) : Elab.Command.CommandElabM (Expr × Json × (Name → Expr) × Expr) := do
  let h := mkFVar ⟨`storedRoster⟩
  let mut projected : Std.HashMap Name (Expr × Expr) := {}
  let mut addresses := #[]
  for i in [:whole.size] do
    let leaf := whole[i]!.2
    let (term,bits) := rosterRoute whole.size i h
    let mut node := p
    for bit in bits.toList do
      unless node.isAppOfArity `And.intro 4 do throwError "Invalid roster path"
      node := node.getAppArgs[if bit == '0' then 2 else 3]!
    unless node == leaf && leaf.isConst do throwError "Wrong roster leaf"
    let name := leaf.constName!
    projected := projected.insert name (leaf,term)
    addresses := addresses.push (Json.arr #[toJson name.toString,toJson bits])
  let body := certified.replace fun t => do
    let n ← t.constName?
    let (original,term) ← projected[n]?
    guard (original == t)
    return term
  let mut roots := #[]
  for name in certified.getUsedConstantsAsSet.toList do
    if projected.contains name then roots := roots.push name
  for name in body.getUsedConstantsAsSet.toList do
    if let some (.thmInfo _) := input[name]? then
      throwError s!"Unprojected theorem {name}"
  unless projected.size == whole.size && body.hasFVar do throwError "Missing roster projection"
  let fn := mkLambda `storedRoster .default z (body.abstract #[h])
  if fn.hasFVar then throwError "Unexpected projection argument"
  return (fn,Json.arr #[Json.arr addresses,named roots.toList],fun n => projected[n]!.2,h)

private def recordBook (input : Pool) (checked : Environment) : Elab.Command.CommandElabM Json := do
  let ns := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
  let spec := ns ++ `AtSolution
  let some (.defnInfo f) := input[spec]? | throwError "Missing AtSolution"
  let (ctx,last) := splitBinders `frame f.value.bindingBody!
  let width := last.getAppNumArgs
  let data := ctx.extract 0 width
  unless width == 19 && last.getAppArgs == data.map (·.x) && last.getAppFn == mkBVar 0 do
    throwError "Changed frame arguments"
  -- This last fact is derived from the original frame and never abstracted
  -- as a new premise. Its partial application Walk M H o may fill S.
  let walk := mkApp4 (mkConst (ns ++ `Walk)) ctx[0]!.x ctx[5]!.x ctx[9]!.x ctx[3]!.x
  let some (.thmInfo walkInfo) := input[ns ++ `frame_walk]? | throwError "Missing frame_walk"
  let indices : Array Nat := #[0,1,2,3,4,5,6,7,8,9,20,21,24,25]
  let terms := indices.map fun i => ctx[i]!.x
  let mut statement := walkInfo.type
  for term in terms do statement := statement.bindingBody!.instantiate1 term
  let instanceProof := mkAppN (mkConst (ns ++ `frame_walk)) terms
  -- No extra binder is added to AtSolution. Project the consequences
  -- of the actual presentation, including its original OrbitSource.
  let some (.thmInfo chartInfo) := input[ns ++ `frame_chart]? | throwError "Missing frame_chart"
  let positions : Array Nat := #[0,10,2,12,13,14,15,16,17,44]
  let actual := positions.map fun i => ctx[i]!.x
  let mut chartTy := chartInfo.type
  for term in actual do chartTy := chartTy.bindingBody!.instantiate1 term
  let mut chartProof := mkAppN (mkConst (ns ++ `frame_chart)) actual
  let mut matching := ctx
  for i in [:19] do
    if i < 18 then
      unless chartTy.isAppOfArity `And 2 do throwError "Missing chart fact"
      matching := matching.push ⟨mkProj `And 0 chartProof,chartTy.getAppArgs[0]!,Name.num `chart i,.default⟩
      chartProof := mkProj `And 1 chartProof
      chartTy := chartTy.getAppArgs[1]!
    else
      matching := matching.push ⟨chartProof,chartTy,Name.num `chart i,.default⟩
  matching := matching.push ⟨instanceProof,statement,`frame_walk,.default⟩
  unless statement.isForall && statement.bindingBody!.isAppOfArity `Iff 2 &&
      statement.bindingBody!.getAppArgs[0]!.getAppFn == walk.getAppFn &&
      statement.bindingBody!.getAppArgs[0]!.appFn! == walk do
    throwError "Wrong walk on the frame"
  let mut whole := #[]
  let mut localResults := #[]
  let mut rows := #[]
  let mut levels : List Name := []
  for n in input.keys.toArray.qsort Name.lt do
    let some (.thmInfo v) := checked.checked.get.find? n | continue
    -- Give unrelated universe binders independent names.
    let params := (List.range v.levelParams.length).map (Name.num n)
    let us := params.map Level.param
    levels := params ++ levels
    let ty := v.type.instantiateLevelParams v.levelParams us
    let pf := mkConst n us
    whole := whole.push (ty,pf)
    if let some (rt,rv,info) := specializeFrame matching (width-1) ty pf then
      if (bindAll true data rt).hasFVar || (bindAll true ctx rv).hasFVar then
        throwError s!"Dependent target {n}"
      rows := rows.push (Json.arr #[toJson n.toString,info])
      localResults := localResults.push (rt,rv)
  unless whole.size > 1 && localResults.size > 1 do throwError "Empty joint proof"
  let (z,p) := conjunction whole
  let (b,q) := conjunction localResults
  unless unpack z p #[] == whole && unpack b q #[] == localResults do
    throwError "Lost a statement in the joint proof"
  let family := bindAll true data b
  let certified := bindAll true ctx q
  if family.hasFVar || certified.hasFVar then throwError "Unresolved frame input"
  let (projected,routes,lookup,source) ← projectRoster input whole z p certified
  let mut k := checked.toKernelEnv
  let a := `ModularAudit.AllStatements
  let c := `ModularAudit.OnOneFrame
  let h := `ModularAudit.SameModel
  let r := `ModularAudit.ReadWhole
  let u := levels.map Level.param
  let result := mkApp2 (mkConst (ns ++ `Book)) z family
  let extract := `ModularAudit.FromRoster
  let proof := mkApp4 (mkConst (ns ++ `model_book)) z family (mkConst a u)
    (mkApp (mkConst extract u) (mkConst a u))
  let back := mkApp3 (mkConst (ns ++ `book_read)) z family (mkConst h u)
  let d := `ModularAudit.Extended
  let i := `ModularAudit.ReadBoth
  let j := `ModularAudit.ReplayBook
  let atFrame := mkApp (mkConst spec) family
  let enlarged := mkApp2 (mkConst (ns ++ `Book)) (mkApp2 (mkConst (ns ++ `AuditFacts)) z family) family
  let applied := `ModularAudit.AppliedAgain
  let fixed := `ModularAudit.Returned
  let recov := `ModularAudit.ReadReturned
  let translated := mkConst extract u
  let appliedProof := mkApp translated (mkConst r u)
  let restored := mkApp2 (mkConst (ns ++ `ReturnedRoster)) z family
  let finalType := mkApp2 (mkConst `And) z
    (mkApp2 (mkConst `And) atFrame (mkApp2 (mkConst (ns ++ `Refolds)) z family))
  let fixedProof := mkApp4 (mkConst (ns ++ `roster_return)) z family translated (mkConst h u)
  let finalProof := mkApp3 (mkConst (ns ++ `roster_read)) z family (mkConst fixed u)
  let extended := mkApp4 (mkConst (ns ++ `book_return)) z family (mkConst applied u) (mkConst h u)
  let pair := mkApp2 (mkConst `And) z atFrame
  let read := mkApp2 (mkConst (ns ++ `return_read)) z family
  let replay := mkApp3 (mkConst (ns ++ `return_replay)) z family (mkConst d u)
  -- Assemble the model, its enlargement and its own reader by three
  -- additional projections. Apart from the types z and family and the
  -- checked translation, only the input and its projections are allowed.
  let rebuild := `ModularAudit.ProjectedReturn
  let last := `ModularAudit.ProjectedRead
  let modelFrom := mkApp4 (lookup (ns ++ `model_book)) z family source (mkApp projected source)
  let rebuildAt := mkApp4 (lookup (ns ++ `roster_return)) z family projected modelFrom
  let readAt := mkApp3 (lookup (ns ++ `roster_read)) z family rebuildAt
  let fromInput := fun term : Expr => mkLambda `storedRoster .default z (term.abstract #[source])
  let rebuildType := mkForall `storedRoster .default z restored
  let readType := mkForall `storedRoster .default z finalType
  let tests := [(a,z,p),(c,atFrame,certified),
                (extract,mkForall `z .default z atFrame,projected),
                (h,result,proof),(r,z,back),(applied,atFrame,appliedProof),
                (rebuild,rebuildType,fromInput rebuildAt),(last,readType,fromInput readAt),
                (fixed,restored,fixedProof),(recov,finalType,finalProof),
                (d,enlarged,extended),(i,pair,mkApp read (mkConst d u)),(j,result,replay)]
  for (name,ty,pf) in tests do
    let d := Declaration.thmDecl {name,levelParams := levels,type := ty,value := pf}
    match k.addDeclCore 0 d none with
    | .ok next => k := next
    | .error ex => throwError "Kernel rejected {name}: {← ex.toMessageData {} |>.toString}"
  -- A proof of the universal implications cannot replace their actual
  -- application to the recovered frame.
  let bad := Declaration.thmDecl {
    name := `ModularAudit.NoApplication, levelParams := levels,
    type := result,value := mkApp4 (mkConst (ns ++ `model_book)) z family (mkConst a u) (mkConst a u)}
  match k.addDeclCore 0 bad none with
  | .ok _ => throwError "Accepted an unapplied inventory"
  | .error _ => pure ()
  let old := Declaration.thmDecl {
    name := `ModularAudit.NoExtension, levelParams := levels,
    type := pair, value := mkApp read (mkConst h u)}
  match k.addDeclCore 0 old none with
  | .ok _ => throwError "Read both inputs from an unextended certificate"
  | .error _ => pure ()
  -- A statement of the same roster cannot stand in for its projected
  -- application. This checks the translation under a variable, not a
  -- special case with a closed proof of the conjunction.
  let wrong := Declaration.thmDecl {
    name := `ModularAudit.NoProjection, levelParams := levels,
    type := mkForall `storedRoster .default z atFrame,value := fromInput source}
  match k.addDeclCore 0 wrong none with
  | .ok _ => throwError "Accepted the identity for the application"
  | .error _ => pure ()
  IO.println s!"One model, {whole.size} statements, {localResults.size} specialized proofs, full readback checked"
  let slots := matching.map fun arg =>
    let head := match arg.dom.getAppFn.constName? with
      | some name => name.toString
      | none => if arg.dom.isForall then "forall" else if arg.dom.isSort then "sort" else "other"
    Json.arr #[toJson arg.nm.eraseMacroScopes.toString,toJson head]
  let full := (slots.push (Json.arr #[toJson "Walk M H o",toJson "forall"])).push
    (Json.arr #[toJson "Table K F",toJson "forall"])
  return Json.arr #[toJson whole.size,toJson levels.length,Json.arr rows,Json.arr full,
                    toJson (tests.map fun t => t.1.toString),routes]
