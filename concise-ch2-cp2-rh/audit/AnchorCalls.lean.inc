/- Count supplied arguments in the actual checked term. Include
   applications under lambdas, pattern matches, and let bindings. -/
private partial def argumentCount (n : Name) (t : Expr) : Nat :=
  if t.isAppOf n then t.getAppNumArgs
  else match t with
    | .app f a => max (argumentCount n f) (argumentCount n a)
    | .lam _ _ b _ => argumentCount n b
    | .letE _ _ a b _ => max (argumentCount n a) (argumentCount n b)
    | .mdata _ a => argumentCount n a
    | .proj _ _ a => argumentCount n a
    | _ => 0
-- inspect applications
  let path := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
  let some (.thmInfo supply) := checked.checked.get.find? (path ++ `anchor_contact)
    | throwError "Missing contact result"
  let mut calls := #[]
  for n in [`contact_blank,`contact_clear,`contact_constant,`contact_decide,`contact_forbid,
            `contact_output,`contact_pole,`contact_project,`spin_only] do
    let count := argumentCount (path ++ n) supply.value
    unless count > 0 do throwError s!"Missing direct use of {n}"
    calls := calls.push (Json.arr #[toJson n.toString,toJson count])
  IO.println s!"Checked direct application of {calls.size} contact and motion lemmas"
