/- Inserted by replay.py after the archived declarations. Only inspection
   code runs here. No declaration being surveyed imports these routines. -/
open Lean

-- Retain the signatures of all theorems and the full original definitions.
-- In particular even the old body of a helper theorem is excluded.
private def surface (c : ConstantInfo) : Array Name :=
  if let .thmInfo v := c then v.type.getUsedConstants else c.getUsedConstantsAsSet.toList.toArray

private def reverseGraph (src : Environment) (roots : Array Name) :
    IO (Std.HashMap Name (Array Name) × Nat × Nat) := do
  let mut pending := roots
  let mut pos := 0
  let mut visited : Std.HashSet Name := {}
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut edges := 0
  while pos < pending.size do
    let n := pending[pos]!
    pos := pos + 1
    if visited.contains n then continue
    visited := visited.insert n
    let some c := src.checked.get.find? n | throw (IO.userError s!"Missing {n}")
    for dep in surface c do
      rev := rev.insert dep ((rev.getD dep #[]).push n)
      pending := pending.push dep
      edges := edges + 1
  return (rev, visited.size, edges)

private def pathsTo (rev : Std.HashMap Name (Array Name)) (marker : Name) :
    Std.HashMap Name (List Name) := Id.run do
  let mut queue := #[marker]
  let mut paths : Std.HashMap Name (List Name) := {}
  paths := paths.insert marker [marker]
  let mut pos := 0
  while pos < queue.size do
    let m := queue[pos]!
    pos := pos + 1
    for n in (rev.getD m #[]).qsort Name.lt do
      if paths.contains n then continue
      paths := paths.insert n (n :: paths[m]!)
      queue := queue.push n
  return paths

-- A successful proof here is a proof in the original imported environment.
-- Its type and its binder domains can themselves carry axioms.
private partial def reflexiveTerm (ty : Expr) : Option Expr := do
  let ty := ty.consumeMData
  if ty.isForall then
    let b ← reflexiveTerm ty.bindingBody!
    return mkLambda ty.bindingName! ty.binderInfo ty.bindingDomain! b
  let f := ty.getAppFn
  if ty.isAppOfArity ``Eq 3 then
    return mkApp2 (mkConst ``Eq.refl f.constLevels!) ty.getAppArgs[0]! ty.getAppArgs[1]!
  if ty.isAppOfArity ``Iff 2 then return mkApp (mkConst ``Iff.rfl) ty.getAppArgs[0]!
  none

private def survey (src : Environment) (roots : Array Name) : IO Json := do
  let (rev, nodes, edges) ← reverseGraph src roots
  let markers := [`Classical.choice, `Quot.sound, `propext, `Quot.map._proof_1,
    `Quotient.map₂._proof_1, `EquivLike.toFunLike._proof_1, `Multiset.Nodup._proof_1]
  let tests := markers.map (fun m => (m, pathsTo rev m))
  let mut data := #[]
  for n in roots do
    let some (.thmInfo th) := src.checked.get.find? n | throw (IO.userError s!"Bad root {n}")
    let mut all := #[]
    let mut path := #[]
    for (m, routes) in tests do
      if let some p := routes[n]? then
        all := all.push m.toString
        if path.isEmpty then path := (p.drop 1 |>.map Name.toString).toArray
    let mut outcome := "other"
    if let some candidate := (if all.isEmpty || n.toString.endsWith ".eq_1" then reflexiveTerm th.type else none) then
      if candidate.getUsedConstants.contains n then throw (IO.userError s!"Circular proof {n}")
      let decl := Declaration.thmDecl {th with name := `Survey ++ n, value := candidate}
      match src.toKernelEnv.addDeclCore 0 decl none with
      | .error _ => outcome := "nonreflexive"
      | .ok _ =>
        let corrupt := Declaration.thmDecl {th with name := `Survey ++ n, value := mkSort .zero}
        match src.toKernelEnv.addDeclCore 0 corrupt none with
        | .ok _ => throw (IO.userError s!"Bad proof accepted {n}")
        | .error _ => outcome := "reflexive"
    data := data.push (toJson #[toJson n.toString, toJson all, toJson path, toJson outcome])
  return Json.mkObj [("nodes", toJson nodes), ("edges", toJson edges), ("roots", toJson data)]
