import Lean
import Candidate
set_option maxHeartbeats 0
open Lean Elab Command
namespace TypePathAudit
def direct (env : Environment) (name : Name) : Array Name :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]

def reachable (env : Environment) (root : Name) : NameHashSet × NameMap Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut parent : NameMap Name := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    for child in direct env name do
      unless parent.contains child || child == root do parent := parent.insert child name
      pending := pending.push child
  return (seen, parent)

def path (parents : NameMap Name) (root target : Name) : Array String := Id.run do
  let mut result := [target.toString]
  let mut current := target
  let mut fuel := parents.size + 1
  while current != root && fuel > 0 do
    fuel := fuel - 1
    match parents.find? current with
    | none => break
    | some p => current := p; result := p.toString :: result
  return result.toArray

def typeReachable (env : Environment) (root : Name) : NameHashSet × NameMap Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut parents : NameMap Name := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    let children := if name == root then
      match env.find? name with | some info => info.type.getUsedConstants | none => #[]
      else direct env name
    for child in children do
      unless parents.contains child || child == root do parents := parents.insert child name
      pending := pending.push child
  return (seen,parents)
run_cmd do
  let env ← getEnv
  let publicRoots := #[`Concise.ConstructiveCompleteness.traceSupported_complete,
    `Concise.NextCompletenessAxiomsDraft.traceSupported_complete,
    `Concise.NextCompletenessAxiomsDraft.children_from_derivations]
  let mut rows : Array Json := #[]
  for root in publicRoots do
    let (seen,parents) := typeReachable env root
    let mut axes : Array Name := #[]
    let some info := env.find? root | throwError "Missing root {root}"
    for c in info.type.getUsedConstants do
      for a in (← collectAxioms c) do
        unless axes.contains a do axes := axes.push a
    for a in axes do
      unless seen.contains a do throwError "Type axiom/path mismatch {root}: {a}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),
      ("traversal",toJson "Only root type references, then complete dependency type/body traversal"),
      ("type_axioms",toJson (axes.qsort Name.lt |>.map Name.toString)),
      ("paths",Json.arr (axes.map fun a => Json.mkObj [("axiom",toJson a.toString),("path",toJson (path parents root a))]))])
  IO.FS.writeFile "/private/tmp/CH2NextCompletenessAxioms/type-origin-paths.json" (Json.arr rows).pretty
  let mut definitions : Array Json := #[]
  for root in #[`Drk.Logicality.NativeArithmetic.termRegisters,
      `Drk.Logicality.NativeArithmetic.formulaRegisters,
      `Drk.Logicality.NativeArithmetic.traceSupported,
      `Drk.Logicality.NativeArithmetic.TraceSupported] do
    let axes ← collectAxioms root
    let (_,parents) := reachable env root
    definitions := definitions.push (Json.mkObj [("root",toJson root.toString),
      ("axioms",toJson (axes.qsort Name.lt |>.map Name.toString)),
      ("paths",Json.arr (axes.map fun a => Json.mkObj [("axiom",toJson a.toString),("path",toJson (path parents root a))]))])
  IO.FS.writeFile "/private/tmp/CH2NextCompletenessAxioms/syntax-origin-paths.json" (Json.arr definitions).pretty
  logInfo m!"Recorded root-type-only paths and four inherited syntax closures"
end TypePathAudit
