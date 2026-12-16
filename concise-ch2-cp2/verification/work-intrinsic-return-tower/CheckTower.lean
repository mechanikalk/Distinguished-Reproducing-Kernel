import ReturnCoTower
import Lean

/-! Check only the declaration closure of co_tower, using the kernel
replay from the preceding coherence package.
Collect the subterms from the source environment, which is discarded as
a source of typing judgments when replay starts. Reject all axiom,
quotient, partial and unsafe declarations. The kernel itself regenerates
the constructors and recursors. The audit compares the requested ones.
-/
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean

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

private def source? (env : Environment) (n : Name) : Option Name := do
  let some i := env.getModuleIdxFor? n |
    none
  return env.header.moduleNames[i]!

private def allowedEnergy : List Name := []

private def forbidden (n : Name) : Bool :=
  n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" || n == `sorryAx

private def directRoot := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_tower

private def forbiddenDirect (n : Name) : Bool :=
  let u := privateToUserName n
  [`Classical.choice, `Quot.sound, `propext,
   `Concise.FieldModel, `Concise.ClaudeModel].any (fun p => p.isPrefixOf u)

/- A module can occur on the import path without contributing to a proof.
Check the actual owner of every constant in the transitive closure, including
private helpers and declarations whose namespace spans multiple modules. -/
private def collectChecked (env : Environment) (roots : List Name) (blocked : Array Name)
    (direct : Bool) : IO (Std.HashMap Name ConstantInfo × NameSet) := do
  let mut closure : CollectAxioms.State := {}
  for r in roots do
    let (_, next) := ((CollectAxioms.collect r).run env).run closure
    unless next.axioms.isEmpty do throw (IO.userError s!"Axioms in {r}: {next.axioms}")
    closure := next
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut owners : NameSet := {}
  for n in closure.visited.toList do
    let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
    let some m := source? env n | throw (IO.userError s!"Unknown source module for {n}")
    if m.toString.startsWith "Energy" || [`thermal.ThermalUnit, `thermal.ReturnBudget].contains m then
      throw (IO.userError s!"Unexpected energy law {n} from {m}")
    if blocked.contains m || forbidden m then
      throw (IO.userError s!"Rejected dependency {n} from module {m}")
    if direct && forbiddenDirect n then
      throw (IO.userError s!"Rejected direct selection dependency {n} from module {m}")
    owners := owners.insert m
    if forbidden n || c.isAxiom || c.isUnsafe || c.isPartial then
      throw (IO.userError s!"Rejected dependency {n}")
    if let .quotInfo _ := c then throw (IO.userError s!"Quotient primitive {n}")
    input := input.insert n c
  return (input, owners)

private def moduleList (path : String) : IO (Array Name) := do
  let names := ((← IO.FS.lines path).map (fun s => s.trimAscii.toString))
    |>.filter (fun s => !s.isEmpty) |>.map String.toName
  if names.isEmpty || names.contains Name.anonymous || names.toList.eraseDups.length != names.size then
    throw (IO.userError s!"Expected a nonempty list of distinct modules in {path}")
  return names

open Elab Command in
run_cmd do
  let env ← getEnv
  let blocked ← moduleList "forbidden.txt"
  let (input, owners) ← collectChecked env [directRoot] blocked true
  let (basis, _) ← collectChecked env [`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_datum] blocked true
  let proofNames := input.toList.filterMap fun (n,c) =>
    match c with
    | .thmInfo _ => some n
    | _ => none
  unless basis.keys.all input.contains do throwError "Missing datum"
  unless input.contains `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.co_original_faces do
    throwError "Missing carry agreement"
  let mut inds : List Name := []
  for (n, c) in input.toList do
    if let .inductInfo i := c then
      inds := n :: inds
      for m in i.all ++ i.ctors do
        unless input.contains m do throwError s!"Incomplete family {n}, missing {m}"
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
  IO.println s!"co_datum uses {basis.size} declarations"
  IO.println s!"co_tower uses {input.size} declarations including {proofNames.length} proofs"
  IO.println s!"Kernel checked {checked.constants.toList.length} declarations including {generated.length} extra recursors, trust 0, imports 0"
  let some (.thmInfo original) := input[directRoot]? | throwError "Missing control"
  let bad := Declaration.thmDecl {original with name := `ReversalChecked.bad, value := mkSort .zero}
  match checked.toKernelEnv.addDeclCore 0 bad none with
  | .ok _ => throwError "Invalid control passed"
  | .error _ => IO.println "Corrupted proof rejected"
  let mut rows := #[]
  for n in input.keys.toArray.qsort Name.lt do
    let some m := source? env n | throwError "Missing module {n}"
    let c := input[n]!
    let deps := c.getUsedConstantsAsSet.toList
    rows := rows.push (Json.arr #[toJson n.toString, toJson m.toString, toJson (kindOf c), named deps])
  let report := Json.mkObj [("root", toJson directRoot.toString), ("basis", named basis.keys),
    ("owners", named owners.toList), ("checked", toJson checked.constants.toList.length),
    ("imports", toJson checked.header.moduleNames.size), ("trust", toJson checked.header.trustLevel.toNat),
    ("proofs", toJson proofNames.length), ("extra", named generated), ("entries", Json.arr rows)]
  IO.println ("TOWER " ++ report.compress)
