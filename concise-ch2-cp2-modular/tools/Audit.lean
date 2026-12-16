import Response
import Model
import Lean.PrettyPrinter

/- This driver is deliberately outside the proof library. Only the
   dependency closure of the named declarations goes to the new kernel. -/
namespace ModularAudit
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 16000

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

private def forbidden (n : Name) : Bool :=
  n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" || n == `sorryAx


private abbrev Pool := Std.HashMap Name ConstantInfo

/-- Include proof terms, types, constructors and complete inductive families. -/
private def collect (start : Environment) (roots : List Name) : IO Pool := do
  let env := start.checked.get
  let mut todo := roots
  let mut input : Pool := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if input.contains n then continue
    let some c := env.find? n | throw (IO.userError s!"Missing {n}")
    if forbidden n || c.isAxiom || c.isUnsafe || c.isPartial ||
        !["theorem","definition","constructor","recursor","inductive"].contains (kindOf c) then
      throw (IO.userError s!"Forbidden {n} of kind {kindOf c}")
    input := input.insert n c
    todo := c.getUsedConstantsAsSet.toList ++ todo
    if let .inductInfo i := c then todo := i.all ++ i.ctors ++ todo
  return input

private def replay (input : Pool) : Elab.Command.CommandElabM (Environment × Nat) := do
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throwError "Expected empty environment"
  let checked ← checkKernel input start
  unless checked.header.moduleNames.isEmpty && checked.header.trustLevel == 0 do
    throwError "Unexpected kernel configuration"
  for (n, c) in input.toList do
    let some d := checked.checked.get.find? n | throwError s!"Not replayed {n}"
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throwError s!"Constructor {n}"
    | .recInfo a, .recInfo b => unless a == b do throwError s!"Recursor {n}"
    | .ctorInfo _, _ | .recInfo _, _ => throwError s!"Wrong kind {n}"
    | _, _ => pure ()
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throwError s!"Changed constant {n}"
  let mut generated := []
  for (n, c) in checked.constants.toList do
    if !input.contains n then
      match c with
      | .recInfo _ => generated := n :: generated
      | _ => throwError s!"Unexpected additional declaration {n}"
  unless checked.constants.toList.length == input.size + generated.length do
    throwError "Unexpected kernel size"
  return (checked, generated.length)

/-- The hypothesis of the recording rule is the entire statement with its
    quantifiers. Check that the same proposition occurs in the result. -/
private def record (input : Pool) (checked : Environment) : Elab.Command.CommandElabM Nat := do
  let write := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.hs_member_write
  let sol := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rax_solution
  let member := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.hs_member
  let mut k := checked.toKernelEnv
  let some (.thmInfo rule) := k.find? write | throwError "Missing writing theorem"
  unless rule.levelParams.isEmpty do throwError "Unexpected universes in writing theorem"
  let mut count := 0
  for n in input.keys.toArray.qsort Name.lt do
    let some (.thmInfo v) := k.find? n | continue
    let proof := mkConst n (v.levelParams.map Level.param)
    let type := (rule.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 proof
    let mut body := type
    for j in [:6] do
      unless body.isForall do throwError s!"Missing binder {j} in record of {n}"
      if j==5 then
        unless body.bindingDomain! == mkAppN (mkConst sol) #[mkBVar 4,mkBVar 3,mkBVar 2,mkBVar 1,mkBVar 0] do
          throwError s!"Wrong solution predicate for {n}"
      body := body.bindingBody!
    unless body == mkAppN (mkConst member) #[mkBVar 5,mkBVar 2,mkBVar 1,v.type] do
      throwError s!"Changed theorem or tables for {n}"
    let decl := Declaration.thmDecl {
      name := Name.num `ModularAudit.Readback count
      levelParams := v.levelParams, type, value := mkApp2 (mkConst write) v.type proof }
    match k.addDeclCore 0 decl none with
    | .ok next => k := next
    | .error ex => throwError s!"Recording failed at {n}: {← ex.toMessageData {} |>.toString}"
    count := count + 1
  unless k.constants.toList.length == checked.constants.toList.length + count do
    throwError "Unexpected recording count"
  return count

open Elab Command in
run_cmd do
  let src ← getEnv
  let names := ((← IO.FS.readFile "roots").splitOn "\n").map String.toName
  let input ← collect src names
  let (checked, generated) ← replay input
  IO.println s!"Replayed {input.size} declarations in an empty kernel with {generated} generated recursors"
  let some (.thmInfo original) := input[`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.hs_response_exists]? |
    throwError "Missing constructed solution"
  let bad := Declaration.thmDecl {original with name := `ModularAudit.invalid, value := mkSort .zero}
  match checked.toKernelEnv.addDeclCore 0 bad none with
  | .ok _ => throwError "Corrupted proof accepted"
  | .error _ => IO.println "Corrupted existence proof rejected"
  let count ← record input checked
  let proofNames := input.toList.filterMap fun (n,c) =>
    if kindOf c == "theorem" then some n else none
  unless count == proofNames.length do throwError "Missing recordings"
  IO.println s!"Recorded and checked {count} entire theorem statements"
  let mut records := #[]
  for n in proofNames.toArray.qsort Name.lt do
    let some (.thmInfo h) := checked.checked.get.find? n | throwError "Expected theorem"
    let mut ctx : LocalContext := {}
    let mut target := h.type
    let mut args := #[]
    while target.isForall do
      let ty := target.bindingDomain!
      let nm := target.bindingName!
      let .ok sort := Kernel.check checked ctx ty
        | throwError s!"Kernel could not type the binder {nm} of {n}"
      let .ok p := Kernel.isDefEq checked ctx sort (mkSort .zero)
        | throwError s!"Kernel could not check the sort of {nm} in {n}"
      let head := match ty.getAppFn.constName? with
        | some c => c.toString
        | none => if ty.isForall then "forall" else if ty.isSort then "sort" else "other"
      args := args.push (Json.arr #[toJson nm.eraseMacroScopes.toString, toJson p,
        toJson head, named ty.getUsedConstantsAsSet.toList])
      let id : FVarId := ⟨.num n args.size⟩
      ctx := ctx.mkLocalDecl id nm ty target.binderInfo
      target := target.bindingBody!.instantiate1 (mkFVar id)
    records := records.push (Json.arr #[toJson n.toString, Json.arr args, named target.getUsedConstantsAsSet.toList])
  let mut rows := #[]
  for n in input.keys.toArray.qsort Name.lt do
    let c := input[n]!
    let sig ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    rows := rows.push (Json.arr #[toJson n.toString, toJson (kindOf c), toJson sig,
      named c.getUsedConstantsAsSet.toList, named c.type.getUsedConstantsAsSet.toList])
  let mut runs := #[]
  for line in (← IO.FS.readFile "groups").splitOn "\n" do
    let label :: keys := line.splitOn " " | throwError "Missing subset"
    let part ← collect src (keys.map String.toName)
    let (_, recursors) ← replay part
    unless part.toList.all (fun (n,_) => input.contains n) do throwError "Unknown subset entry"
    let proofs := (part.toList.filter fun (_,c) => kindOf c == "theorem").length
    IO.println s!"{label}: {part.size} declarations, {proofs} theorems, {recursors} extra recursors"
    runs := runs.push (Json.arr #[toJson label, toJson part.size, toJson proofs, toJson recursors])
  IO.FS.writeFile "audit.json" (Json.arr #[Json.arr rows,Json.arr records,Json.arr runs,
    toJson generated,toJson count]).compress
end ModularAudit
