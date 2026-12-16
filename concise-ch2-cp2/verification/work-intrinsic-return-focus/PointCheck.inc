/- Expand the sentence. Reject every binder outside the point
   type, except proof-independent implications. Indices start at 0. -/
namespace PointCheck
open Lean

private def point : Expr := .fvar ⟨`PointCheck.point⟩
private def edge : Expr := .fvar ⟨`PointCheck.edge⟩

private def varIndex (depth : Nat) (e : Expr) : Except String Json := do
  match e.consumeMData with
  | .bvar n =>
    if n < depth then return toJson n
    throw "unbound point"
  | _ => throw ("nonvariable argument " ++ toString e)

private partial def read (env : Environment) (depth : Nat) (raw : Expr) : Except String Json := do
  let e := raw.consumeMData.headBeta.consumeMData
  let go := read env depth
  let h := e.getAppFn
  let args := e.getAppArgs
  match h with
  | .mdata _ f => go (mkAppN f args)
  | .letE _ _ v b _ => go (mkAppN (b.instantiate1 v) args)
  | .forallE _ ty b _ =>
    if !args.isEmpty then throw "applied forall"
    if ty.consumeMData == point then
      return Json.arr #[toJson "all", ← read env (depth+1) b]
    if b.hasLooseBVar 0 then throw "proof-dependent quantifier"
    return Json.arr #[toJson "imp", ← go ty, ← go (b.instantiate1 point)]
  | .fvar _ =>
    if h != edge || args.size != 2 then throw "free symbol"
    return Json.arr #[toJson "Q", ← varIndex depth args[0]!, ← varIndex depth args[1]!]
  | .const n _ =>
    if n == ``Exists && args.size == 2 && args[0]!.consumeMData == point then
      let body := mkApp (args[1]!.liftLooseBVars 0 1) (.bvar 0)
      return Json.arr #[toJson "ex", ← read env (depth+1) body]
    if n == ``Eq && args.size == 3 && args[0]!.consumeMData == point then
      return Json.arr #[toJson "=", ← varIndex depth args[1]!, ← varIndex depth args[2]!]
    if [``And,``Or,``Iff].contains n && args.size == 2 then
      return Json.arr #[toJson n.toString, ← go args[0]!, ← go args[1]!]
    if n == ``Not && args.size == 1 then
      return Json.arr #[toJson "not", ← go args[0]!]
    if n == ``False && args.isEmpty then return Json.arr #[toJson "false"]
    if (`Concise).isPrefixOf n then
      if let some (.defnInfo d) := env.find? n then
        return ← go (mkAppN d.value args)
    throw ("unexpected constant or domain " ++ toString n ++ " / " ++ toString args.size)
  | _ => throw ("unsupported expression " ++ toString h)

run_meta do
  let root := mkApp2 (mkConst ``Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.fc_sentence) point edge
  match read (← getEnv) 0 root with
  | .ok out => IO.println ("POINT_SENTENCE " ++ out.compress)
  | .error msg => throwError "{msg}"

end PointCheck
