import TurnAdjoint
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

private def mixedRoot :=
  `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit.paired_squares

private def directRoot :=
  `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit.script_roots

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
    if [`thermal.ReturnBudget, `thermal.ThermalUnit].contains m || m.toString.startsWith "Energy" then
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
  let mods ← moduleList "modules.txt"
  let blocked ← moduleList "forbidden.txt"
  for m in mods do
    unless env.header.moduleNames.contains m do throwError "Unimported module {m}"
  for m in env.header.moduleNames do
    if m.toString.startsWith "Energy" then throwError "Unexpected ledger import {m}"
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

  -- The script limit theorem must run without either field namespace.
  let prior : Array Name := #[`ModCellBase, `ModCellShift, `ModCellRead, `ModCellReturn, `ModComplete, `ModMeasure, `ModSpinScalar, `ModSpinAction, `ModSpin, `ModUniform, `ModNative, `ModDatum, `ModPlane, `ModLive, `ModAnti, `ModOrient, `ModFinite, `ModCentral, `ModNormalize, `ModEntry, `ModCases, `ModMixed, `ModReturnPair]
  let previous := env.constants.toList.filterMap fun (n,_) => do
    let m ← source? env n
    if prior.contains m then some n else none
  unless previous.length == 88 do throwError "Incomplete predecessor"
  let (input, owners) ← collectChecked env (types.keys ++ previous) blocked false
  let (core, _) ← collectChecked env [directRoot] blocked true
  let (mixed, _) ← collectChecked env [mixedRoot] blocked true
  let proofNames := input.toList.filterMap fun (n,c) =>
    match c with
    | .thmInfo _ => some n
    | _ => none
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
  let mut traces := #[]
  for n in names.qsort Name.lt do
    let some _ := source? env n | throwError "Unknown source {n}"
    let (graph, _) ← collectChecked env [n] blocked false
    let dependencies := graph.keys.filter (fun m => types.contains m && m != n)
    traces := traces.push (Json.mkObj [("root",toJson n.toString),
      ("size",toJson graph.size),("local",named dependencies)])
  let report := Json.mkObj [("rows", Json.arr rows), ("traces",Json.arr traces),
    ("imports",toJson checked.header.moduleNames.size),("trust",toJson checked.header.trustLevel.toNat),
    ("theorems",toJson proofs.size),("declarations",toJson rows.size),
    ("checked",toJson checked.constants.toList.length),("generated",toJson generated.length),
    ("proofs",toJson proofNames.length),("owners",named owners.toList),
    ("terms",named input.keys),("excluded",toJson (blocked.map Name.toString)),
    ("support",toJson directRoot.toString),("native_core", named core.keys),
    ("mixed",toJson mixedRoot.toString),("mixed_core", named mixed.keys)]
  IO.println ("REPORT " ++ report.compress)
  IO.println s!"Replayed {input.size} submitted declarations with {proofNames.length} proofs and {generated.length} additional recursors"
  IO.println s!"Native root recovery uses {core.size} terms and the operator pair uses {mixed.size} terms. Checked {checked.constants.toList.length} declarations at trust level zero."
  let roots := proofs
  let allProofs := proofNames.length
  let some (.thmInfo original) := input[directRoot]? | throwError "Missing control"
  let bad := Declaration.thmDecl {original with name := `ScriptChecked.bad, value := mkSort .zero}
  match checked.toKernelEnv.addDeclCore 0 bad none with
  | .ok _ => throwError "Invalid control passed"
  | .error _ => IO.println "Corrupted proof rejected"
  -- Rebuild the receipts from the checked environment independently in each pass.
  for early in [false, true] do
    let mut recorded : List Name := []
    let mut universal : List Name := []
    let mut k := checked.toKernelEnv
    let rule := if early then `Concise.FieldModel.early_constructed else `Concise.FieldModel.verify_proof
    let some (.thmInfo rv) := k.find? rule | throwError "Missing recording theorem"
    unless rv.levelParams.isEmpty do throwError "Polymorphic recording theorem"
    let bit := if early then `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Early else `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
    let full := if early then `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.record_early else `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.record
    let some (.thmInfo sv) := k.find? full | throwError "Bad solution rule"
    unless sv.levelParams.isEmpty do throwError "Polymorphic solution rule"
    let mut idx := 0
    for n in input.keys.toArray.qsort Name.lt do
      let some (.thmInfo v) := k.find? n | continue
      let arg := mkConst n (v.levelParams.map Level.param)
      let value := mkApp2 (mkConst rule) v.type arg
      let applied := rv.type.bindingBody!.instantiate1 v.type
      let ty := applied.bindingBody!.instantiate1 arg
      unless ty.isAppOfArity bit 3 && ty.appArg! == v.type &&
          ty.appFn!.appArg!.isConstOf `Concise.FieldModel.constructedTable do
        throwError s!"Unexpected membership type for {n}"
      let name := Name.num `ScriptChecked.membership idx
      let decl : Declaration := .thmDecl {name, levelParams := v.levelParams, type := ty, value}
      match k.addDeclCore 0 decl none with
      | .ok after => k := after
      | .error ex => throwError s!"Recording rejected for {n}: {← ex.toMessageData {} |>.toString}"
      recorded := n :: recorded
      let model := if early then `Concise.FieldModel.early_complex else `Concise.FieldModel.record_temperature
      let some (.thmInfo mv) := k.find? model | throwError "Missing model rule"
      let mt := (mv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      unless mt.isAppOfArity bit 3 && mt.appArg! == v.type &&
          mt.appFn!.appArg!.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries 2 &&
          mt.appFn!.appArg!.appArg!.isAppOfArity `Concise.FieldModel.compactPoint 2 do
        throwError s!"Incorrect model table for {n}"
      let note : Declaration := .thmDecl {
        name := Name.num `ScriptChecked.complex idx
        levelParams := v.levelParams, type := mt, value := mkApp2 (mkConst model) v.type arg }
      match k.addDeclCore 0 note none with
      | .ok after => k := after
      | .error _ => throwError s!"Model recording rejected for {n}"
      -- Instantiate the result for every table passing WholeComparison.
      -- The proof argument is the original theorem, never its fixed-table receipt.
      let sol := (sv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
      let mut body := sol
      for i in [:3] do
        unless body.isForall do throwError s!"Missing solution binder for {n}"
        if i == 2 then
          unless body.bindingDomain!.isAppOfArity `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison 2 &&
              body.bindingDomain!.appArg! == mkBVar 0 do
            throwError "Unexpected universal premise"
        body := body.bindingBody!
      unless body.isAppOfArity bit 3 && body.appArg! == v.type &&
          body.appFn!.appArg! == mkBVar 1 && body.appFn!.appFn!.appArg! == mkBVar 2 do
        throwError s!"Incorrect solution attribution for {n}"
      let check : Declaration := .thmDecl {
        name := Name.num `ScriptChecked.everyRealization idx
        levelParams := v.levelParams
        type := sol
        value := mkApp2 (mkConst full) v.type arg }
      match k.addDeclCore 0 check none with
      | .ok after => k := after
      | .error ex => throwError s!"Universal recording rejected for {n}: {← ex.toMessageData {} |>.toString}"
      universal := n :: universal
      idx := idx + 1
    unless recorded.length == allProofs && roots.all (fun n => recorded.contains n) do
      throwError "Missing theorem membership"
    unless universal == recorded do throwError "Unequal membership scopes"
    unless k.constants.toList.length == checked.constants.toList.length + 2 * recorded.length + universal.length do
      throwError "Unexpected post-recording kernel size"
    let scope := if early then "first-step and all radial fixed-state" else "verified-bit"
    IO.println s!"Verified {recorded.length} {scope} memberships each on the constructed table, on the countable complex model and universally under WholeComparison"
