/- Audit only. The environment replay loop is from the earlier
   work-intrinsic-state-extension/quotient/boundary-input.txt. -/
namespace Concise.SwapAudit
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 12000
private def checkKernel (input : Std.HashMap Name ConstantInfo) (start : Environment) :
    IO Environment := do
  let mut pending : Array (Name × NameSet × Declaration) := #[]
  for (n, c) in input.toList do
    let mut deps := c.getUsedConstantsAsSet
    let decl : Declaration ← match c with

      | .quotInfo _ =>
        if n != `Quot then continue
        deps := ({} : NameSet).insert `Eq
        pure .quotDecl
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


private def dependencies (c : ConstantInfo) : Array Name := Id.run do
  let mut out := c.getUsedConstantsAsSet.toList.toArray
  if let .inductInfo i := c then out := out ++ i.all.toArray ++ i.ctors.toArray
  if let .quotInfo _ := c then out := out ++ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq].toArray
  return (out.qsort Name.lt).toList.eraseDups.toArray

open Lean.Elab.Command in
run_cmd do
  let src ← getEnv
  let roots : Array Name := #[SWAP_ROOTS]
  let comparisons : List (Name × Name) := [SWAP_COMPARISONS]
  SWAP_FIXES
  let mut pending := roots
  let mut visited : Std.HashMap Name ConstantInfo := {}
  let mut causes : Std.HashMap Name Name := {}
  let mut corrected := #[]
  let mut idx := 0
  while idx < pending.size do
    let n := pending[idx]!
    idx := idx + 1
    if visited.contains n then continue
    let some c := src.checked.get.find? n | throwError "Unavailable {n}"
    let c ← match fixes.lookup n with
      | none => pure c
      | some m => do
        let .thmInfo old := c | throwError "Expected theorem {n}"
        let some (.thmInfo alt) := src.checked.get.find? m | throwError "No repair {m}"
        unless old.type == alt.type && old.levelParams == alt.levelParams do
          throwError "Incorrect replacement at {n}"
        pure (.thmInfo {old with value := mkConst m (old.levelParams.map Level.param)})
    if let some m := fixes.lookup n then
      corrected := corrected.push (toJson [n.toString,m.toString])
    if c.isUnsafe || c.isPartial || c.isAxiom || (comparisons.isEmpty && kindOf c == "opaque") then
      let mut path := [n]
      let mut prev := n
      for _ in [:80] do
        let some p := causes[prev]? | break
        path := p :: path
        prev := p
      throwError "Excluded dependency {path}"
    visited := visited.insert n c
    let deps := dependencies c
    for d in deps do
      unless visited.contains d || causes.contains d do causes := causes.insert d n
    pending := pending ++ deps
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throwError "Expected an empty kernel"
  let fresh ← checkKernel visited start
  unless fresh.header.moduleNames.isEmpty && fresh.header.trustLevel == 0 do
    throwError "Unexpected kernel flags"
  let mut entries := #[]
  let mut generated := #[]
  for n in visited.keys.toArray.qsort Name.lt do
    let c := visited[n]!
    let some k := fresh.checked.get.find? n | throwError "Missing {n}"
    unless c.type == k.type && c.levelParams == k.levelParams &&
        c.value? true == k.value? true && kindOf c == kindOf k do
      throwError "Incorrect replay of {n}"
    entries := entries.push (toJson #[toJson n.toString,toJson (kindOf c),
      toJson ((dependencies c).map Name.toString)])
  for (n,c) in fresh.constants.toList do
    if visited.contains n then continue
    unless kindOf c == "recursor" do throwError "Unexpected generated {n}"
    generated := generated.push n.toString
  let mut checkedRows := #[]
  for n in roots do
    let (_,scan) := ((CollectAxioms.collect n).run fresh).run {}
    unless scan.axioms.isEmpty do throwError "Axiom dependency {n}"
    let some c := fresh.checked.get.find? n | throwError "Missing root {n}"
    if let .thmInfo u := c then
      let bad := Declaration.thmDecl {u with name := `Rejected ++ n, value := mkSort .zero}
      match fresh.toKernelEnv.addDeclCore 0 bad none with
      | .ok _ => throwError "Corrupted theorem accepted for {n}"
      | .error _ => pure ()
    let ty ← liftTermElabM do return (← Meta.ppExpr c.type).pretty 105
    checkedRows := checkedRows.push <| Json.mkObj [
      ("name",toJson n.toString), ("type",toJson ty), ("kind",toJson (kindOf c)),
      ("axioms",toJson (scan.axioms.toList.map Name.toString)),
      ("corrupt_rejected",toJson (kindOf c == "theorem"))]
  let mut verified := #[]
  for (n,m) in comparisons do
    let some (.thmInfo old) := src.checked.get.find? m | throwError "Missing original {m}"
    if (fresh.checked.get.find? m).isSome then throwError "Original proof used {m}"
    let some c := fresh.checked.get.find? n | throwError "Missing comparison {n}"
    let expr ← match c with
      | .thmInfo t => do
        let .forallE _ hyp tail _ := t.type | throwError "Missing swap premise {n}"
        unless hyp.isConstOf `Concise.Swap.Swap && !tail.hasLooseBVars do
          throwError "Incorrect premise {n}"
        pure tail
      | .defnInfo d => pure d.value
      | _ => throwError "Unexpected kind {n}"
    let expanded := expr.replace fun e =>
      if e.isConstOf `Concise.Front.tailConclusion._proof_1 ||
          e.isConstOf `Concise.Swap.tail._proof_1 then
        (fresh.checked.get.find? e.constName!).bind (·.value? true)
      else none
    unless expanded == old.type && c.levelParams == old.levelParams do
      throwError "Statement mismatch {n} vs {m}"
    verified := verified.push (toJson [n.toString,m.toString])
  let mut rejected := #[]
  for n in [`Concise.Swap.Swap,`Concise.Swap.Prefixed] do
    let some (.defnInfo d) := fresh.checked.get.find? n | throwError "No swap {n}"
    let .app (.app (.app (.const `Eq us) α) lhs) _ := d.value | throwError "No equality {n}"
    let direct := mkApp2 (mkConst `Eq.refl us) α lhs
    let test := fun ty => Declaration.thmDecl {
      name := `LiteralProbe, type := ty, value := direct, levelParams := [] }
    match fresh.toKernelEnv.addDeclCore 0 (test (mkApp3 (mkConst `Eq us) α lhs lhs)) none with
    | .ok _ => pure ()
    | .error _ => throwError "Equal lists failed control test {n}"
    match fresh.toKernelEnv.addDeclCore 0 (test d.value) none with
    | .ok _ => throwError "Swapped lists reduced to equal names {n}"
    | .error _ => rejected := rejected.push n.toString
  let result := Json.mkObj [
    ("rows",Json.arr checkedRows), ("entries",Json.arr entries), ("repairs",Json.arr corrected),
    ("generated",toJson (generated.qsort (· < ·))), ("comparisons",Json.arr verified),
    ("literal_rejected",toJson rejected), ("imports",toJson fresh.header.moduleNames.size),
    ("trust",toJson fresh.header.trustLevel.toNat), ("checked",toJson fresh.constants.toList.length)]
  IO.println ("SWAP_REPORT " ++ result.compress)
end Concise.SwapAudit
