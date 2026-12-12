import Lean
import SoundnessReductionDraft
import Concise.ConstructiveWitness
set_option maxHeartbeats 0
open Lean Elab Command
namespace SoundnessReductionAudit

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
  let names := #[`Concise.ConstructiveWitness.check_encoded,
    `Concise.ConstructiveWitness.accepted_encoded,
    `Drk.Logicality.NativeArithmetic.inferTraceProof,
    `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number,
    `Drk.Logicality.NativeArithmetic.number_substituteNFormula,
    `Drk.Logicality.NativeArithmetic.evalNumber_substituteA,
    `Drk.Logicality.NativeArithmetic.number_boundedAt,
    `Drk.Logicality.NativeArithmetic.checkClosed,
    `Drk.Logicality.NativeArithmetic.checkClosedNe,
    `Concise.SoundnessReductionDraft.accepted_iff_infer,
    `Concise.SoundnessReductionDraft.arithmetic_sound,
    `Concise.SoundnessReductionDraft.eval_congr,
    `Concise.SoundnessReductionDraft.formula_congr,
    `Concise.SoundnessReductionDraft.formula_substitution,
    `Concise.SoundnessReductionDraft.formula_sound,
    `Concise.SoundnessReductionDraft.trace_sound,
    `Concise.SoundnessReductionDraft.check_sound,
    `Concise.SoundnessReductionDraft.raw_sound,
    `Concise.SoundnessReductionDraft.raw_acceptance_sound]
  let mut rows : Array Json := #[]
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "Missing {n}"
    let axioms ← collectAxioms n
    let (seen, parents) := reachable env n
    let paths := axioms.map fun a => Json.mkObj [
      ("axiom",toJson a.toString),("path",toJson (path parents n a))]
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("axioms",toJson (axioms.map Name.toString)),
      ("reachable_count",toJson seen.size),("axiom_paths",Json.arr paths)])
  IO.FS.writeFile "/private/tmp/CH2SoundnessReduction/diagnostic.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} foundation endpoints"

run_cmd do
  let env ← getEnv
  let forbidden := #[`Drk.Logicality.NativeArithmetic.inferAProof,
    `Drk.Logicality.NativeArithmetic.inferNProof,
    `Drk.Logicality.NativeArithmetic.inferTraceProof,
    `Drk.Logicality.NativeArithmetic.checkTraceProof,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode,
    `Drk.Logicality.NativeArithmetic.inferAProof_sound_number,
    `Drk.Logicality.NativeArithmetic.inferNProof_sound_number,
    `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number,
    `Drk.Logicality.NativeArithmetic.decodeTraceProof,
    `Drk.Logicality.NativeArithmetic.decodeNFormula,
    `Drk.Logicality.NativeArithmetic.encodeTraceProof,
    `Drk.Logicality.NativeArithmetic.encodeNFormula,
    `Drk.Logicality.NativeArithmetic.number_boundedAt,
    `Drk.Logicality.NativeArithmetic.number_substituteNFormula,
    `Drk.Logicality.NativeArithmetic.evalNumber_closedValue,
    `Drk.Logicality.NativeArithmetic.evalNumber_substituteA,
    `Drk.Logicality.NativeArithmetic.number_lessAt_closed,
    `propext, `Quot.sound, `funext,
    `Nat.exists_eq_add_of_le, `Nat.add_sub_of_le,
    `Function.update_idem, `Function.update_comm, `Classical.choice,
    `Concise.ConstructiveTreeChecker.inferAProof_eq,
    `Concise.ConstructiveTreeChecker.inferNProof_eq,
    `Concise.ConstructiveTraceChecker.infer_eq,
    `Concise.ConstructiveTraceChecker.check_eq,
    `Concise.ConstructiveTraceChecker.accepted_exactly,
    `Concise.ConstructiveCodecs.checkTraceProofCode_eq,
    `Concise.ConstructiveCodecs.decodeTraceProof_eq,
    `Concise.ConstructiveCodecs.decodeNFormula_eq,
    `Concise.ConstructiveWitness.decode_encoded,
    `Concise.ConstructiveWitness.decode_children_encoded,
    `Concise.ConstructiveWitness.check_encoded,
    `Concise.ConstructiveWitness.accepted_encoded,
    `Concise.ConstructiveWitness.legacy_accepts_encoded,
    `Concise.ConstructiveEncoders.encodeTraceProof_eq,
    `sorryAx]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `SoundnessReductionDraft do continue
    let axioms ← collectAxioms name
    let (seen, _) := reachable env name
    for n in forbidden do
      if seen.contains n then throwError "Forbidden old checker route {name} -> {n}"
    unless axioms.isEmpty do throwError "Unexpected axioms {name}: {axioms}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),
      ("reachable_count",toJson seen.size)])
  IO.FS.writeFile "/private/tmp/CH2SoundnessReduction/owned-routes.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} owned declarations have empty axiom lists and exclude legacy checker/comparison routes"


run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (`Concise.SoundnessReductionDraft.arithmetic_sound, #[
      `Concise.ConstructiveTreeChecker.inferAProofConstructive,
      `Concise.SoundnessReductionDraft.eval_closed,
      `Concise.SoundnessReductionDraft.eval_substitution]),
    (`Concise.SoundnessReductionDraft.formula_sound, #[
      `Concise.SoundnessReductionDraft.arithmetic_sound,
      `Concise.SoundnessReductionDraft.formula_substitution]),
    (`Concise.SoundnessReductionDraft.trace_sound, #[
      `Drk.Logicality.NativeArithmetic.TraceProof.rec,
      `Concise.ConstructiveTraceChecker.checkChildren,
      `Concise.SoundnessReductionDraft.formula_sound,
      `Concise.SoundnessReductionDraft.formula_substitution]),
    (`Concise.SoundnessReductionDraft.raw_sound, #[
      `Concise.ConstructiveCodecs.checkTraceProofCode,
      `Concise.ConstructiveCodecs.decodeTraceProof,
      `Concise.ConstructiveCodecs.decodeNFormula,
      `Concise.SoundnessReductionDraft.check_sound]),
    (`Concise.SoundnessReductionDraft.raw_acceptance_sound, #[
      `Concise.SoundnessReductionDraft.raw_sound,
      `Concise.SoundnessReductionDraft.trace_sound])]
  let mut rows : Array Json := #[]
  for (root, required) in checks do
    let (seen, _) := reachable env root
    for n in required do
      unless seen.contains n do throwError "Missing required route {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),("reachable_count",toJson seen.size)])
  IO.FS.writeFile "/private/tmp/CH2SoundnessReduction/required-routes.json" (Json.arr rows).pretty
  logInfo m!"Checked {rows.size} required semantic routes"
end SoundnessReductionAudit
