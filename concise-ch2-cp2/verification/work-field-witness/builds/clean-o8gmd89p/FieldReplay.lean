import FieldSelection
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

/- Restrict exclusions to the two tactic programs, the notation declarations
in those files, the compiler's recursive implementations and any generated
constructor equality lemmas. Ordinary helpers, matcher definitions, field
projections and generated proof terms are included. No excluded name is
allowed in the dependency closure of any included declaration. -/
private def exclusion? (env : Environment) (m n : Name) (c : ConstantInfo) : Option String :=
  let name := privateToUserName n
  let s := name.toString
  if (m == `FieldBase && (`Concise.FieldModel.RingNF).isPrefixOf name) ||
      (m == `ClaudeField && (`Concise.ClaudeModel.RingNF).isPrefixOf name) then
    some "ring tactic"
  else if (m == `FieldBase || m == `ClaudeField) && (kindOf c == "definition") &&
      (s.contains "___macroRules_" || s.contains "___unexpand_" ||
       s.endsWith ".«term𝟘»" || s.endsWith ".«term𝟙»" || s.endsWith ".«term_†»") then
    some "notation"
  else if c.isPartial && s.endsWith "._unsafe_rec" && (env.checked.get.find? n.getPrefix).isSome then
    some "compiler recursion"
  else if s.endsWith ".injEq" && kindOf c == "theorem" then
    match env.checked.get.find? n.getPrefix with
    | some (.ctorInfo _) => some "generated constructor equality"
    | _ => none
  else none

private def collectChecked (env : Environment) (roots : List Name) (excluded : NameSet) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut closure : CollectAxioms.State := {}
  for r in roots do
    let (_, next) := ((CollectAxioms.collect r).run env).run closure
    unless next.axioms.isEmpty do throw (IO.userError s!"Axioms in {r}: {next.axioms}")
    closure := next
  let mut input : Std.HashMap Name ConstantInfo := {}
  for n in closure.visited.toList do
    let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
    if excluded.contains n || forbidden n || c.isAxiom || c.isUnsafe || c.isPartial then
      throw (IO.userError s!"Rejected dependency {n}")
    if let .quotInfo _ := c then throw (IO.userError s!"Quotient primitive {n}")
    input := input.insert n c
  return input

private def verifyFamily (env : Environment) (label : String) (roots : List Name)
    (types : Std.HashMap Name String) (excluded : NameSet) (includeAll : Bool := false) : IO Json := do
  if roots.isEmpty then throw (IO.userError s!"Empty replay family {label}")
  let mut statements := #[]
  for r in roots do
    let some (.thmInfo _) := env.checked.get.find? r | throw (IO.userError s!"Not a theorem {r}")
    let some t := types[r]? | throw (IO.userError s!"Root outside the inventory {r}")
    statements := statements.push (r.toString, toJson t)
  let input ← collectChecked env (if includeAll then types.keys else roots) excluded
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
  -- Check a separate membership term for each theorem, including dependencies.
  -- All original declarations have passed the kernel before this phase.
  let mut recorded : List Name := []
  if includeAll then
    let mut k := checked.toKernelEnv
    let rule := `Concise.FieldModel.verify_proof
    let some (.thmInfo rv) := k.find? rule | throw (IO.userError "Missing recording theorem")
    unless rv.levelParams.isEmpty do throw (IO.userError "Polymorphic recording theorem")
    let bit := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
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
      let name := Name.num `FieldChecked.membership idx
      let decl : Declaration := .thmDecl {name, levelParams := v.levelParams, type := ty, value}
      match k.addDeclCore 0 decl none with
      | .ok after => k := after
      | .error ex => throw (IO.userError s!"Recording rejected for {n}: {← ex.toMessageData {} |>.toString}")
      recorded := n :: recorded
      idx := idx + 1
    unless roots.all (fun n => recorded.contains n) do throw (IO.userError "Missing theorem membership")
    IO.println s!"One fixed table: checked {recorded.length} membership proofs"
  IO.println s!"{label}: replayed {roots.length} theorem roots from {input.size} declarations, kernel generated {generated.length} additional recursors"
  return Json.mkObj [("roots", named roots), ("root_types", Json.mkObj statements.toList),
    ("submitted", named input.keys), ("inductives", named inds),
    ("dependency_theorems", named proofNames), ("verified_memberships", named recorded),
    ("generated_recursors", named generated),
    ("checked_size", toJson checked.constants.toList.length),
    ("initial_size", toJson start.constants.toList.length),
    ("trust_level", toJson checked.header.trustLevel.toNat),
    ("import_count", toJson checked.header.moduleNames.size)]

open Elab Command in
run_cmd do
  let env ← getEnv
  let mods := ((← IO.FS.lines "modules.txt").map (fun s => s.trimAscii.toString.toName))
    |>.filter (· != Name.anonymous)
  if mods.isEmpty || mods.toList.eraseDups.length != mods.size || mods.contains `FieldReplay then
    throwError "Expected a nonempty list of distinct model modules"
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
    else
      let u := privateToUserName n
      if (`Concise.FieldModel).isPrefixOf u || (`Concise.ClaudeModel).isPrefixOf u then
        throwError "Module {m} owning {n} is missing from modules.txt"
  for m in mods do
    unless seen.contains m do throwError "Empty module inventory for {m}"
  let mut rows := #[]
  let mut skipped := #[]
  let mut excluded : NameSet := {}
  let mut math : Array Name := #[]
  let mut proofs : Array Name := #[]
  let mut types : Std.HashMap Name String := {}
  for n in names.qsort Name.lt do
    let some c := env.checked.get.find? n | throwError "Missing owned declaration {n}"
    let some m := source? env n | throwError "Missing source module for {n}"
    if c.isAxiom || forbidden n then throwError "Rejected owned declaration {n}"
    let k := kindOf c
    let fields := [("name", toJson n.toString), ("module", toJson m.toString), ("kind", toJson k)]
    let axes ← collectAxioms n
    if let some why := exclusion? env m n c then
      unless axes.all (fun a => [`propext, `Quot.sound, `Classical.choice].contains a) do
        throwError "Unexpected axiom in excluded declaration {n}: {axes}"
      skipped := skipped.push (Json.mkObj (fields ++
        [("reason", toJson why), ("axioms", named axes.toList)]))
      excluded := excluded.insert n
      continue
    unless axes.isEmpty do throwError "Axioms in {n}: {axes}"
    let isProof := k == "theorem"
    if isProof then proofs := proofs.push n
    math := math.push n
    let statement ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    types := types.insert n statement
    rows := rows.push (Json.mkObj (fields ++ [("type", toJson statement),
      ("is_theorem", toJson isProof), ("axioms", named axes.toList)]))
  unless rows.size + skipped.size == names.size do throwError "Incomplete ownership inventory"
  let checked ← collectChecked env math.toList excluded
  IO.println s!"Verified {math.size} mathematical declarations including {proofs.size} theorem roots in {mods.size} modules, excluded {skipped.size} auxiliaries"
  let main ← verifyFamily env "Unconditional" [`Concise.FieldModel.unconditional] types excluded
  let selected ← verifyFamily env "Selected source" [`Concise.FieldModel.selected_source] types excluded
  let all ← verifyFamily env "All mathematics" proofs.toList types excluded true
  let report := Json.mkObj [("status", toJson "passed"),
    ("owned_modules", toJson (mods.map Name.toString)),
    ("actual_imports", toJson (env.header.moduleNames.map Name.toString)),
    ("owned_count", toJson rows.size), ("theorem_count", toJson proofs.size),
    ("excluded_count", toJson skipped.size), ("declaration_count", toJson names.size),
    ("owned_dependencies", named checked.keys),
    ("rows", Json.arr rows), ("excluded", Json.arr skipped),
    ("unconditional", main), ("selected_source", selected), ("all_theorems", all)]
  IO.FS.writeFile "field-audit.json" report.pretty
