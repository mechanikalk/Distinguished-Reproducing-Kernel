import Lean
import Candidate
import Concise.ConstructiveWitness
set_option maxHeartbeats 0
open Lean Elab Command
namespace StrictNextRoutes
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

run_cmd do
  let env ← getEnv
  let forbidden := #[
    `Drk.Logicality.NativeArithmetic.traceSupported_complete,
    `Drk.Logicality.NativeArithmetic.traceSupported_derivation,
    `Drk.Logicality.NativeArithmetic.inferAProof,
    `Drk.Logicality.NativeArithmetic.inferNProof,
    `Drk.Logicality.NativeArithmetic.inferTraceProof,
    `Drk.Logicality.NativeArithmetic.checkTraceChildren,
    `Drk.Logicality.NativeArithmetic.checkTraceProof,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode,
    `Drk.Logicality.NativeArithmetic.checkClosed,
    `Drk.Logicality.NativeArithmetic.checkClosedNe,
    `Drk.Logicality.NativeArithmetic.decodeATerm,
    `Drk.Logicality.NativeArithmetic.decodeEquation,
    `Drk.Logicality.NativeArithmetic.decodeNFormula,
    `Drk.Logicality.NativeArithmetic.decodeAProof,
    `Drk.Logicality.NativeArithmetic.decodeNProof,
    `Drk.Logicality.NativeArithmetic.decodeTraceProof,
    `Drk.Logicality.NativeArithmetic.encodeTraceProof,
    `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number,
    `Concise.ConstructiveTreeChecker.checkClosed_eq,
    `Concise.ConstructiveTreeChecker.checkClosedNe_eq,
    `Concise.ConstructiveTreeChecker.inferAProof_eq,
    `Concise.ConstructiveTreeChecker.inferNProof_eq,
    `Concise.ConstructiveTraceChecker.infer_eq,
    `Concise.ConstructiveTraceChecker.children_eq,
    `Concise.ConstructiveTraceChecker.check_eq,
    `Concise.ConstructiveTraceChecker.accepted_exactly,
    `Concise.ConstructiveCodecs.checkTraceProofCode,
    `Concise.ConstructiveCodecs.checkTraceProofCode_eq,
    `Concise.ConstructiveWitness.check_encoded,
    `Concise.ConstructiveCompleteness.infer_closed_of_values,
    `Concise.ConstructiveCompleteness.children_from_derivations,
    `Concise.ConstructiveCompleteness.traceSupported_derivation,
    `Concise.ConstructiveCompleteness.traceSupported_complete,
    `sorryAx]
  for n in forbidden do
    unless (env.find? n).isSome do throwError "Unknown forbidden name {n}"
  let prefixes := #["Drk.Logicality.NativeArithmetic.decode", "Drk.Logicality.NativeArithmetic.infer",
    "Drk.Logicality.NativeArithmetic.checkTrace", "Drk.Logicality.NativeArithmetic.checkNProof",
    "Drk.Logicality.NativeArithmetic.checkAProof"]
  let mut rows : Array Json := #[]
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless #[`Helpers, `Candidate].contains env.header.moduleNames[idx]! do continue
    let (seen,_) := reachable env name
    for n in forbidden do
      if seen.contains n then throwError "Forbidden {name} -> {n}"
    for n in seen.toArray do
      if prefixes.any (fun prefix => n.toString.startsWith prefix) then
        throwError "Forbidden prefix {name} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson name.toString),("forbidden",toJson (forbidden.map Name.toString)),
      ("forbidden_prefixes",toJson prefixes),("reachable_count",toJson seen.size),("passed",toJson true)])
  let required := #[`Concise.NextCompletenessAxiomsDraft.children_from_derivations,
    `Concise.NextCompletenessAxiomsDraft.notLess_closed_parts,
    `Concise.NextCompletenessAxiomsDraft.bounded_closed_parts,
    `Concise.ConstructiveTraceChecker.infer,
    `Concise.ConstructiveTraceChecker.checkChildren,
    `Concise.ConstructiveSoundness.formula_substitution,
    `Drk.Logicality.NativeArithmetic.number_boundedAt]
  let root := `Concise.NextCompletenessAxiomsDraft.traceSupported_complete
  let (seen,parents) := reachable env root
  for n in required do
    unless seen.contains n do throwError "Missing direct structural completeness route: {n}"
  IO.FS.writeFile "/private/tmp/CH2NextCompletenessAxioms/strict-routes.json" (Json.mkObj [
    ("owned_routes",Json.arr rows),("root",toJson root.toString),
    ("required",Json.arr (required.map fun n => Json.mkObj [("name",toJson n.toString),("path",toJson (path parents root n))]))]).pretty
  logInfo m!"Passed {rows.size} strict full-closure routes and actual candidate derivation requirements"
end StrictNextRoutes
