import Lean.Elab.Command

/- This driver is deliberately outside the proof library. Only the
   dependency closure of the named declarations goes to the new kernel. -/
namespace ModularAudit
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 16000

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

def kindOf : ConstantInfo → String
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


abbrev Pool := Std.HashMap Name ConstantInfo

/-- Include proof terms, types, constructors and complete inductive families. -/
def collect (start : Environment) (roots : List Name) : IO Pool := do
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

def scope : Name := `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
def entries : List Name := [scope ++ `thermal_feedback_from_datum,
    scope ++ `thermal_rebuild_from_datum,
    scope ++ `sight_return,
    scope ++ `thermal_sight_from_datum,
    scope ++ `thermal_three_from_datum,
    scope ++ `thermal_trace_one_from_datum,
    scope ++ `thermal_trace_blank_from_datum,
    scope ++ `trace_stages_from_datum,
    scope ++ `record_return_from_datum]
def examples : List Name := [scope ++ `thermal_feedback_witness,
    scope ++ `thermal_rebuild_witness,
    scope ++ `sight_model,
    scope ++ `thermal_sight_witness,
    scope ++ `thermal_three_witness,
    scope ++ `thermal_trace_one_witness,
    scope ++ `thermal_trace_blank_witness,
    scope ++ `trace_stages_witness,
    scope ++ `record_return_witness]
def goal : Name := scope ++ `polar_select
def closed := scope ++ `polar_closed

/-- Produce a transient list of direct dependencies and their source modules.
    The Python checker compares this list against a release digest. -/
def describe (src : Environment) (input : Pool) (file : String) : IO Unit := do
  let mut edges := #[]
  for (n,c) in input.toList do
    let some idx := src.getModuleIdxFor? n | throw (IO.userError s!"Missing source of {n}")
    let origin := src.header.moduleNames[idx.toNat]!
    if origin == `ModelBaseNormalizer || origin == `ModelFieldNormalizer ||
        (`Lean).isPrefixOf origin || (`Std).isPrefixOf origin then
      throw (IO.userError s!"Elaboration tool in the proof of {n}")
    edges := edges.push (Json.arr #[toJson n.toString, toJson (kindOf c),
      toJson origin.toString, toJson (c.getUsedConstantsAsSet.toList.map Name.toString)])
  IO.FS.writeFile file (Json.arr edges).compress

open Elab Command in
def audit (withExamples : Bool) : CommandElabM Unit := do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Use the official Lean 4.29.1 release"
  let src ← getEnv
  let original ← collect src [goal]
  let general ← collect src entries
  let input ← if withExamples then collect src (examples ++ entries) else pure general
  describe src input (if withExamples then "full.json" else "general.json")
  IO.println s!"Selection {original.size}, general {general.size}, current replay {input.size}."
  if !withExamples && (src.contains closed || src.contains `Concise.ClaudeModel.Fld) then
    throwError "Unexpected model import before verification of the general results"
  for ex in examples, entry in entries do
    let proof ← collect src [entry]
    unless proof.contains goal do throwError s!"Missing path to selection from {entry}"
    if withExamples then
      let deps := input[ex]!.getUsedConstantsAsSet
      unless deps.contains entry && deps.contains closed && deps.contains (scope ++ `polar_recover)
          && !input[ex]!.type.isForall do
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
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul, `Concise.FieldModel, `Concise.ClaudeModel].any (fun p => p.isPrefixOf n) then
      throwError s!"Model or native arithmetic in general argument {n}"

  if withExamples then
    unless !input[closed]!.type.isForall && input[closed]!.getUsedConstantsAsSet.contains goal do
      throwError "Expected a closed instance of selection"
  let mut checked := none
  for count in [5, 8, 9] do
    let roots := entries.take count ++ (if withExamples then examples.take count else [])
    let subset ← collect src roots
    let (fresh,extra) ← replay subset
    IO.println s!"Empty kernel, trust 0. Replayed {count} results, {subset.size} declarations, {extra} generated recursors."
    if count == 9 then checked := some fresh
  let some result := checked | throwError "Final replay missing"
  let tests := if withExamples then closed :: examples else goal :: entries
  for n in tests do
    let some (.thmInfo th) := input[n]? | throwError s!"Missing theorem {n}"
    let bad := Declaration.thmDecl {th with name := `ModularAudit.invalid, value := mkSort .zero}
    match result.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError s!"Accepted damaged proof for {n}"
    | .error _ => pure ()
  IO.println s!"Rejected {tests.length} damaged proofs. No axioms, placeholders, unsafe terms or quotients."

end ModularAudit
