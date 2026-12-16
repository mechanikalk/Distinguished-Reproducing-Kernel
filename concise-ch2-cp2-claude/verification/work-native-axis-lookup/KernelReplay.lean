import NativeLookupSolution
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

private def verifyFamily (env : Environment) (roots : List Name) : IO Json := do
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut inds : List Name := []
  for r in roots do
    let some (.thmInfo _) := env.checked.get.find? r
      | throw (IO.userError s!"Not a theorem {r}")
    let (_, closure) := ((CollectAxioms.collect r).run env).run {}
    for n in closure.visited.toList do
      if input.contains n then continue
      let some c := env.checked.get.find? n | throw (IO.userError s!"Missing {n}")
      if c.isAxiom || c.isUnsafe || c.isPartial then throw (IO.userError s!"Rejected {n}")
      match c with
      | .quotInfo _ => throw (IO.userError s!"Quotient primitive {n}")
      | .inductInfo _ => inds := n :: inds
      | _ => pure ()
      input := input.insert n c
  for n in inds do
    let i := input[n]!.inductiveVal!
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
    unless c.type == d.type && c.levelParams == d.levelParams &&
        c.value? true == d.value? true do throw (IO.userError s!"Changed constant {n}")
  let mut generated := []
  for (n, c) in checked.constants.toList do
    if !input.contains n then
      match c with
      | .recInfo _ => generated := n :: generated
      | _ => throw (IO.userError s!"Unexpected additional declaration {n}")
  IO.println s!"Replayed {roots.length} proofs from {input.size} declarations, kernel generated {generated.length} additional recursors"
  return Json.mkObj [("roots", named roots), ("submitted", named input.keys),
    ("inductives", named inds), ("generated_recursors", named generated),
    ("checked_size", toJson checked.constants.toList.length),
    ("initial_size", toJson start.constants.toList.length),
    ("trust_level", toJson checked.header.trustLevel.toNat),
    ("import_count", toJson checked.header.moduleNames.size)]

open Elab Command in
run_cmd do
  let env ← getEnv
  let direct := [
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.earlier_key,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.position,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.visible,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Serial.at_position,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Back.input,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Six.read,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.selected_bound,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.RowEquation.back,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.ThreeBack.pressure,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.Six.pressure]
  let other := [
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.byLocation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.conditional_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.rows_iff_solution,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.six_iff_inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.verification,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.returned_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.strengthened_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.same_support,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.still_original,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.strengthened_values,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.same_models,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.pressure_rows,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.threeBack_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.rowEquation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.byLocation_six,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.pressure_six,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.six_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.byLocation_pressure,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.recover_inputs,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.fold_by_location,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.all_steps,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.one_certificate_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.recovered_support,
    `Concise.NativeIncidenceDiagram.LocalBook.Axis.close_rows]
  let intrinsic ← verifyFamily env direct
  let full ← verifyFamily env (direct ++ other)
  let report := Json.mkObj [("intrinsic", intrinsic), ("all_public", full)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-axis-lookup/kernel-replay.json" report.pretty
