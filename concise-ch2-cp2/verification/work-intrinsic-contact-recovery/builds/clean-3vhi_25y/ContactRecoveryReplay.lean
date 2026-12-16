import ContactRecoveryEntry
import Lean

/-! Construct a new, empty kernel environment for each family of proofs.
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
  let i ← env.getModuleIdxFor? n
  return env.header.moduleNames[i]!

private def forbidden (n : Name) : Bool :=
  n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" || n == `sorryAx

private def directRoot :=
  `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contact.select

private def recoveryRoot :=
  `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Contact.criterion

private def witnessRoot :=
  `Concise.FieldModel.Euclid.failed_contact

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

/- Save only checked declarations, with no environment extensions or
   module dependencies. The separate reader typechecks the proof bodies. -/
private def exportProof (env : Environment) (file : String) (mod : Name) : IO Unit := do
  let names := (env.constants.toList.map Prod.fst).toArray.qsort Name.lt
  let values ← names.mapM fun n => do
    let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
    return c
  saveModuleData file mod {
    isModule := false, imports := #[], constNames := names,
    constants := values, extraConstNames := #[], entries := #[] }
  -- Keep only the deterministic compressed copy of this fresh export.
  let pack ← IO.Process.output { cmd := "/usr/bin/gzip", args := #["-n", "-1", file] }
  unless pack.exitCode == 0 do throw (IO.userError s!"gzip failed: {pack.stderr}")

private def verifyClosure (env : Environment) (label : String) (roots : List Name)
    (types : Std.HashMap Name String) (blocked : Array Name) (includeAll : Bool := false) : IO Json := do
  if roots.isEmpty then throw (IO.userError s!"Empty replay family {label}")
  let mut statements := #[]
  for r in roots do
    let some (.thmInfo _) := env.checked.get.find? r | throw (IO.userError s!"Not a theorem {r}")
    let some t := types[r]? | throw (IO.userError s!"Root outside the inventory {r}")
    statements := statements.push (r.toString, toJson t)
  let (input, owners) ← collectChecked env (if includeAll then types.keys else roots)
    blocked (roots == [directRoot])
  let proofNames := input.toList.filterMap fun (n,c) =>
    match c with
    | .thmInfo _ => some n
    | _ => none
  let mut inds : List Name := []
  for (n, c) in input.toList do
    if let .inductInfo i := c then
      inds := n :: inds
      for m in i.all ++ i.ctors do
        unless input.contains m do throw (IO.userError s!"Incomplete family {n}, missing {m}")
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throw (IO.userError "Expected empty environment")
  let checked ← checkKernel input start
  unless checked.header.moduleNames.isEmpty && checked.header.trustLevel == 0 do
    throw (IO.userError "Unexpected kernel configuration")
  for (n, c) in input.toList do
    let some d := checked.checked.get.find? n | throw (IO.userError s!"Not replayed {n}")
    match c, d with
    | .ctorInfo a, .ctorInfo b => unless a == b do throw (IO.userError s!"Constructor {n}")
    | .recInfo a, .recInfo b => unless a == b do throw (IO.userError s!"Recursor {n}")
    | .ctorInfo _, _ | .recInfo _, _ => throw (IO.userError s!"Wrong kind {n}")
    | _, _ => pure ()
    unless kindOf c == kindOf d && c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Changed constant {n}")
  let mut generated := []
  for (n, c) in checked.constants.toList do
    if !input.contains n then
      match c with
      | .recInfo _ => generated := n :: generated
      | _ => throw (IO.userError s!"Unexpected additional declaration {n}")
  unless checked.constants.toList.length == input.size + generated.length do
    throw (IO.userError "Unexpected kernel size")
  if roots == [directRoot] then
    exportProof checked "Direct.proof" `DirectProof
  -- Check a separate membership term for each theorem, including dependencies.
  -- All original declarations have passed the kernel before this phase.
  let mut recorded : List Name := []
  let mut universal : List Name := []
  if includeAll then
    let mut k := checked.toKernelEnv
    let rule := `Concise.FieldModel.verify_proof
    unless source? env rule == some `FieldWitness && input.contains rule do
      throw (IO.userError "Expected FieldWitness recording theorem in proof closure")
    let some (.thmInfo rv) := k.find? rule | throw (IO.userError "Missing recording theorem")
    unless rv.levelParams.isEmpty do throw (IO.userError "Polymorphic recording theorem")
    let bit := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
    let full := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.record_in_solutions
    unless source? env full == some `DecisionEntry && input.contains full do
      throw (IO.userError "Missing realization recording theorem")
    let some (.thmInfo sv) := k.find? full | throw (IO.userError "Bad solution rule")
    unless sv.levelParams.isEmpty do throw (IO.userError "Polymorphic solution rule")
    let mut idx := 0
    for n in input.keys.toArray.qsort Name.lt do
      let some (.thmInfo v) := k.find? n | continue
      let arg := mkConst n (v.levelParams.map Level.param)
      let value := mkApp2 (mkConst rule) v.type arg
      let applied := rv.type.bindingBody!.instantiate1 v.type
      let ty := applied.bindingBody!.instantiate1 arg
      unless ty.isAppOfArity bit 3 && ty.appArg! == v.type &&
          ty.appFn!.appArg!.isConstOf `Concise.FieldModel.constructedTable do
        throw (IO.userError s!"Unexpected membership type for {n}")
      let name := Name.num `ContactChecked.membership idx
      let decl : Declaration := .thmDecl {name, levelParams := v.levelParams, type := ty, value}
      match k.addDeclCore 0 decl none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      recorded := n :: recorded
      -- Instantiate an independent theorem for every fully realized table.
      -- The proof argument is the original theorem, never its fixed-table receipt.
      let sol := (sv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      let mut body := sol
      for _ in [:4] do
        unless body.isForall do throw (IO.userError s!"Missing solution binder for {n}")
        body := body.bindingBody!
      unless body.isAppOfArity bit 3 && body.appArg! == v.type &&
          body.appFn!.appArg! == mkBVar 2 && body.appFn!.appFn!.appArg! == mkBVar 3 do
        throw (IO.userError s!"Incorrect solution attribution for {n}")
      let check : Declaration := .thmDecl {
        name := Name.num `ContactChecked.everyRealization idx
        levelParams := v.levelParams
        type := sol
        value := mkApp2 (mkConst full) v.type arg }
      match k.addDeclCore 0 check none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Universal recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      universal := n :: universal
      idx := idx + 1
    unless recorded.length == proofNames.length && roots.all (fun n => recorded.contains n) do
      throw (IO.userError "Missing theorem membership")
    unless universal == recorded do throw (IO.userError "Unequal membership scopes")
    -- Only the selection closure is also distributed for detached replay.
    unless k.constants.toList.length == checked.constants.toList.length + recorded.length + universal.length do
      throw (IO.userError "Unexpected post-recording kernel size")
    IO.println s!"Memberships checked in the fixed table and in every full realization: {recorded.length} each"
  IO.println s!"{label}: replayed {roots.length} theorem roots from {input.size} declarations, kernel generated {generated.length} additional recursors"
  return Json.mkObj [("roots", named roots), ("root_types", Json.mkObj statements.toList),
    ("dependency_modules", named owners.toList),
    ("submitted", named input.keys), ("inductives", named inds),
    ("dependency_theorems", named proofNames), ("verified_memberships", named recorded),
    ("realization_memberships", named universal),
    ("generated_recursors", named generated),
    ("checked_size", toJson checked.constants.toList.length),
    ("initial_size", toJson start.constants.toList.length),
    ("trust_level", toJson checked.header.trustLevel.toNat),
    ("import_count", toJson checked.header.moduleNames.size)]

private def moduleList (path : String) : IO (Array Name) := do
  let names := ((← IO.FS.lines path).map (fun s => s.trimAscii.toString))
    |>.filter (fun s => !s.isEmpty) |>.map String.toName
  if names.isEmpty || names.contains Name.anonymous || names.toList.eraseDups.length != names.size then
    throw (IO.userError s!"Expected a nonempty list of distinct modules in {path}")
  return names

open Elab Command in
run_cmd do
  let env ← getEnv
  let mods ← moduleList "modules.txt"
  let blocked ← moduleList "forbidden.txt"
  if mods.contains `ContactRecoveryReplay || !mods.contains `ContactRecoveryEntry then
    throwError "Expected ContactRecoveryEntry and no replay program in modules.txt"
  for m in mods do
    unless env.header.moduleNames.contains m do throwError "Unimported module {m}"
  for m in env.header.moduleNames do
    if forbidden m then throwError "Rejected import {m}"
  let mut names := #[]
  let mut seen : NameSet := {}
  for (n, _) in env.constants.toList do
    let some m := source? env n | continue
    if mods.contains m then
      names := names.push n
      seen := seen.insert m
  for m in mods do
    unless seen.contains m do throwError "Empty module inventory for {m}"
  let mut rows := #[]
  let mut proofs : Array Name := #[]
  let mut types : Std.HashMap Name String := {}
  for n in names.qsort Name.lt do
    let some c := env.checked.get.find? n | throwError "Missing owned declaration {n}"
    let some m := source? env n | throwError "Missing source module for {n}"
    if c.isAxiom || forbidden n then throwError "Rejected owned declaration {n}"
    let k := kindOf c
    let fields := [("name", toJson n.toString), ("module", toJson m.toString), ("kind", toJson k)]
    let axes ← collectAxioms n
    unless axes.isEmpty do throwError "Axioms in {n}: {axes}"
    let isProof := k == "theorem"
    if isProof then proofs := proofs.push n
    let statement ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    types := types.insert n statement
    rows := rows.push (Json.mkObj (fields ++ [("type", toJson statement),
      ("is_theorem", toJson isProof), ("axioms", named axes.toList)]))
  unless rows.size == names.size do throwError "Incomplete ownership inventory"
  IO.println s!"Verified {rows.size} declarations including {proofs.size} theorem roots in {mods.size} modules"
  let direct ← verifyClosure env "Selection on the original points" [directRoot] types blocked
  let recovery ← verifyClosure env "Reconstruction without a named origin" [recoveryRoot] types blocked
  let witness ← verifyClosure env "Failure of total convergence" [witnessRoot] types blocked
  let all ← verifyClosure env "All mathematics" proofs.toList types blocked true
  let deps ← IO.ofExcept (all.getObjVal? "submitted")
  let report := Json.mkObj [("status", toJson "passed"),
    ("owned_modules", toJson (mods.map Name.toString)),
    ("forbidden_modules", toJson (blocked.map Name.toString)),
    ("actual_imports", toJson (env.header.moduleNames.map Name.toString)),
    ("owned_count", toJson rows.size), ("theorem_count", toJson proofs.size),
    ("excluded_count", toJson 0), ("declaration_count", toJson names.size),
    ("owned_dependencies", deps), ("rows", Json.arr rows), ("excluded", Json.arr #[]),
    ("direct", direct), ("recovery", recovery), ("witness", witness), ("all_theorems", all)]
  IO.FS.writeFile "contact-audit.json" report.pretty
