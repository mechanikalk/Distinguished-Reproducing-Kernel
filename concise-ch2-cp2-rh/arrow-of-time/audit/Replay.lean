import ThermalThree
import Lean.PrettyPrinter

/- This driver is deliberately outside the proof library. Only the
   dependency closure of the named declarations goes to the new kernel. -/
namespace ModularAudit
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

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
open Elab Command in
run_cmd do
  let src ← getEnv
  let scope := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
  let entries := [scope ++ `thermal_feedback_from_datum, scope ++ `thermal_rebuild_from_datum,
    scope ++ `sight_return, scope ++ `thermal_sight_from_datum, scope ++ `thermal_three_from_datum]
  let examples := [scope ++ `thermal_feedback_witness, scope ++ `thermal_rebuild_witness,
    scope ++ `sight_model, scope ++ `thermal_sight_witness, scope ++ `thermal_three_witness]
  let goal := scope ++ `polar_select
  let original ← collect src [goal]
  let general ← collect src entries
  let input ← collect src (examples ++ entries)
  unless original.size == 3266 do throwError "Unexpected selection closure"
  for ex in examples, entry in entries do
    let proof ← collect src [entry]
    unless proof.contains goal do throwError s!"Missing path to selection from {entry}"
    unless (← collect src [ex]).contains entry && !input[ex]!.type.isForall do
      throwError s!"Expected a closed witness using {entry}"
    let mut want := original[goal]!.type
    let mut got := general[entry]!.type
    for _ in [:3] do
      unless want.isForall && got.isForall && want.binderInfo == got.binderInfo &&
          want.bindingDomain! == got.bindingDomain! do
        throwError s!"Changed parameter or datum in {entry}"
      want := want.bindingBody!
      got := got.bindingBody!
    if got.isForall then throwError s!"Extra input after datum in {entry}"
    IO.println s!"{entry.getString!} matches polar_select ({proof.size} declarations)."

  for n in general.keys do
    unless original.contains n ||
        ((n.toString.startsWith "Concise." || n.toString.startsWith "Contact.") &&
         ["theorem","definition"].contains (kindOf general[n]!)) do
      throwError s!"Extra foundation {n}"
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul, `Concise.FieldModel].any (fun p => p.isPrefixOf n) then
      throwError s!"Model or native arithmetic in general argument {n}"

  let files := [`ArrowGeometry, `ArrowMeasurements, `ArrowHistory, `ArrowPaired,
    `ThermalFeedbackComparison, `ThermalReconstruction, `SightViews, `SightCollision, `SightFacts,
    `SightLoss, `SightReturn, `ThermalException, `ThermalSight, `ThermalSymmetry, `ThermalObservability,
    `ThermalThree]
  let mut localNames : NameSet := {}
  for file in files do
    let some idx := src.header.moduleNames.idxOf? file | throwError s!"Absent module {file}"
    for c in src.header.moduleData[idx]!.constants do
      unless input.contains c.name do throwError s!"Unused local declaration {c.name}"
      localNames := localNames.insert c.name

  let (suppliers,_) ← readModuleData "terms"
  let mut matched := 0
  for c in suppliers.constants do
    if let some d := input[c.name]? then
      unless !localNames.contains c.name && kindOf c == kindOf d && c.levelParams == d.levelParams &&
          c.type == d.type && c.value? true == d.value? true do throwError s!"Changed supplier {c.name}"
      matched := matched + 1
  unless input.size == matched + localNames.toList.length && original.keys.all (fun n => !localNames.contains n) do
    throwError "The pinned archive does not cover the nonlocal proof terms"
  IO.println s!"{matched} inherited declarations, including all {original.size} selection declarations."
  IO.println s!"All {localNames.toList.length} local declarations are used."
  IO.println "No extra host foundations, native arithmetic or field model in the general arguments."
  let (_,generalExtra) ← replay general
  IO.println s!"General proof replay passed ({general.size} declarations and {generalExtra} extra recursors)."
  let (checked,generated) ← replay input
  IO.println s!"Replay with all closed witnesses passed ({input.size} declarations and {generated} extra recursors)."
  IO.println "Both replays started empty with zero trust. No axioms, placeholders, unsafe terms or quotients."

  -- A valid replay must reject a replacement of each proof by Prop.
  for n in entries do
    let some (.thmInfo th) := input[n]? | throwError s!"Missing theorem {n}"
    let bad := Declaration.thmDecl {th with name := `ModularAudit.invalid, value := mkSort .zero}
    match checked.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError s!"Accepted damaged proof for {n}"
    | .error _ => IO.println s!"Rejected a damaged proof for {n.getString!}."

  -- Only this package's ledger is new. The checked predecessor ledger
  -- supplies the other signatures and bodies for offline inspection.
  let mut rows := #[]
  for n in localNames.toList.toArray.qsort Name.lt do
    let c := input[n]!
    let statement ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    let mut body := ""
    if let .defnInfo d := c then
      body ← liftTermElabM do return (← Meta.ppExpr d.value).pretty 110
    if statement.contains '⋯' || body.contains '⋯' then throwError s!"Elided local term {n}"
    let deps := c.getUsedConstantsAsSet.toList.toArray.qsort Name.lt
    rows := rows.push (Json.arr #[toJson n.toString, toJson (kindOf c), toJson statement,
      toJson (deps.map Name.toString), toJson body])
  IO.FS.writeFile "local.json" (Json.arr rows).compress

end ModularAudit
