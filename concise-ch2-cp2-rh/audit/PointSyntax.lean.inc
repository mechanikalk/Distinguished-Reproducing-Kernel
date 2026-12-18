/- This syntax check runs outside the mathematical development.
   Inspect the actual expressions from the replay, including every
   named subformula. No unfolding of the solution is allowed. -/
namespace PointSyntax

private def ns := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
private def carrier := mkFVar ⟨`carrier⟩
private def point := mkFVar ⟨`point⟩
private def relation := mkFVar ⟨`relation⟩
private def relType := mkForall .anonymous .default carrier (mkForall .anonymous .default carrier (mkSort .zero))
private def levelName := ns ++ `PathLevel
private def defs : List Name := [`Contact.Row, `Contact.A, `Contact.Agree] ++
  [`LocalAnchor, `LocalStep, `SharedContact, `ContactPath, `PathReturn, `PathAxis,
   `PathMatch, `PathTurn, `PathValue, `PathMul, `PathSum, `PathOpposite, `PathLevel,
   `PathCubic, `PathCompact, `PathPartner].map (ns ++ ·)

private def inputRelation (e : Expr) : Bool :=
  e == relation || e == mkApp3 (mkConst levelName) carrier relation point

private partial def formula (v : Expr) : Except String Unit := do
  let e := v.consumeMData
  match e with
  | .letE _ ty val body _ =>
    unless ty == relType && inputRelation val do throw "unexpected local relation"
    formula (body.instantiate1 val)
  | .forallE _ ty body _ =>
    if ty == carrier then
      formula (body.instantiate1 point)
    else
      if body.hasLooseBVars then throw "quantifier outside the point type"
      formula ty
      formula body
  | _ =>
    let a := e.getAppArgs
    let head := e.getAppFn
    if head == relation && a == #[point,point] then return
    let some k := head.constName? | throw s!"unexpected term {e}"
    if k == `False && a.isEmpty then return
    if k == `Eq && a == #[carrier,point,point] then return
    if k == `Not && a.size == 1 then return ← formula a[0]!
    if [`And,`Or,`Iff].contains k && a.size == 2 then
      formula a[0]!
      return ← formula a[1]!
    if k == `Exists && a.size == 2 && a[0]! == carrier then
      let .lam _ ty body _ := a[1]! | throw "bad existential"
      unless ty == carrier do throw "bad existential domain"
      return ← formula (body.instantiate1 point)
    if defs.contains k && a.size >= 2 && a[0]! == carrier && inputRelation a[1]! &&
        (a.toList.drop 2).all (· == point) then return
    throw s!"unapproved atom or binder {k}"

private def arguments (e : Expr) : Except String Expr := do
  let mut t := e
  for (dom,val) in [(mkSort (Level.succ .zero),carrier),(relType,relation)] do
    unless (t.isLambda || t.isForall) && t.bindingDomain! == dom do
      throw s!"unexpected parameters at {t}"
    t := t.bindingBody!.instantiate1 val
  while (t.isLambda || t.isForall) && t.bindingDomain! == carrier do
    t := t.bindingBody!.instantiate1 point
  return t

private def inspect (env : Environment) : Except String Unit := do
  for k in defs ++ [`Contact.Match] do
    let some (.defnInfo info) := env.checked.get.find? k | throw s!"missing formula {k}"
    let body ← arguments info.value
    let res := formula body
    if k == `Contact.Match then
      unless res matches .error _ do throw "accepted a quantifier over transformations"
    else if let .error err := res then throw s!"{k}: {err}"
  for k in [`incidence_criterion,`incidence_mark,`incidence_datum,`incidence_select] do
    let some (.thmInfo info) := env.checked.get.find? (ns ++ k) | throw s!"missing theorem {k}"
    let t ← arguments info.type
    let body ← if k == `incidence_select then do
      unless t.isForall do throw "missing input"
      pure t.bindingDomain!
    else do
      unless t.isAppOfArity `Iff 2 do throw "missing characterization"
      pure t.appArg!
    if let .error err := formula body then throw s!"{k}: {err}"

def check (env : Environment) : Elab.Command.CommandElabM Unit := do
  if let .error err := inspect env then throwError "{err}"
  IO.println s!"Checked {defs.length} point definitions, three right-hand sides and selection input"
  IO.println "Rejected unrestricted motion quantification in original comparison"

end PointSyntax
