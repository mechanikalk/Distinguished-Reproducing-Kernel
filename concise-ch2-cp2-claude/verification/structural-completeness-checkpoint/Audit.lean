import Lean
import Concise.ConstructiveCompleteness
import Concise.ConstructiveWitness
set_option maxHeartbeats 0
open Lean Elab Command
namespace CompletenessAudit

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

def normName (n : Name) : Name :=
  if n == `Drk.Logicality.NativeArithmetic.inferTraceProof then
    `Concise.ConstructiveTraceChecker.infer else n

def levelJson : Level → Json
  | .zero => toJson (["zero"] : List String)
  | .succ a => Json.arr #[toJson "succ", levelJson a]
  | .max a b => Json.arr #[toJson "max", levelJson a, levelJson b]
  | .imax a b => Json.arr #[toJson "imax", levelJson a, levelJson b]
  | .param n => Json.arr #[toJson "param", toJson n.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]

partial def exprJson : Expr → Json
  | .bvar n => Json.arr #[toJson "bvar", toJson n]
  | .fvar n => Json.arr #[toJson "fvar", toJson n.name.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]
  | .sort u => Json.arr #[toJson "sort", levelJson u]
  | .const n us => Json.arr #[toJson "const", toJson (normName n).toString, toJson (us.map levelJson)]
  | .app f a => Json.arr #[toJson "app", exprJson f, exprJson a]
  | .lam _ t b bi => Json.arr #[toJson "lam", toJson (reprStr bi), exprJson t, exprJson b]
  | .forallE _ t b bi => Json.arr #[toJson "forall", toJson (reprStr bi), exprJson t, exprJson b]
  | .letE _ t v b nd => Json.arr #[toJson "let", toJson nd, exprJson t, exprJson v, exprJson b]
  | .lit (.natVal n) => Json.arr #[toJson "nat", toJson n]
  | .lit (.strVal s) => Json.arr #[toJson "string", toJson s]
  | .mdata _ b => exprJson b
  | .proj n i b => Json.arr #[toJson "proj", toJson (normName n).toString, toJson i, exprJson b]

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
    `sorryAx]
  for n in forbidden do
    unless (env.checked.get.find? n).isSome do throwError "Missing forbidden constant {n}"
  let checks : Array (Name × Array Name) := #[
    (`Concise.ConstructiveCompleteness.infer_closed_of_values,
      #[`Concise.ConstructiveTraceChecker.infer, `Drk.Logicality.NativeArithmetic.closedValue]),
    (`Concise.ConstructiveCompleteness.children_from_derivations,
      #[`Concise.ConstructiveTraceChecker.checkChildren, `Concise.ConstructiveTraceChecker.infer]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation,
      #[`Concise.ConstructiveCompleteness.children_from_derivations,
        `Concise.ConstructiveCompleteness.infer_closed_of_values,
        `Concise.ConstructiveTreeChecker.inferAProofConstructive,
        `Concise.ConstructiveTreeChecker.inferNProofConstructive,
        `Concise.ConstructiveTraceChecker.infer,
        `Concise.ConstructiveTraceChecker.checkChildren,
        `Concise.ConstructiveSoundness.formula_substitution,
        `Drk.Logicality.NativeArithmetic.number_boundedAt]),
    (`Concise.ConstructiveCompleteness.traceSupported_complete,
      #[`Concise.ConstructiveCompleteness.traceSupported_derivation,
        `Drk.Logicality.NativeArithmetic.traceSupported_sound,
        `Concise.ConstructiveCompleteness.children_from_derivations])]
  let mut rows : Array Json := #[]
  let mut routes : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `Concise.ConstructiveCompleteness do continue
    let axioms ← collectAxioms name
    let (seen, parents) := reachable env name
    for n in forbidden do
      if seen.contains n then throwError "Forbidden route {name} -> {n}"
    for a in axioms do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains a do
        throwError "Unexpected axiom {name}: {a}"
    let paths := axioms.map fun a => Json.mkObj [
      ("axiom",toJson a.toString),("path",toJson (path parents name a))]
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.qsort Name.lt |>.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),
      ("reachable_count",toJson seen.size),("axiom_paths",Json.arr paths)])
    for (root, required) in checks do
      unless root == name do continue
      for n in required do
        unless seen.contains n do throwError "Missing required route {root} -> {n}"
      routes := routes.push (Json.mkObj [("root",toJson root.toString),
        ("required",toJson (required.map Name.toString)),("forbidden",toJson (forbidden.map Name.toString)),
        ("required_paths",Json.arr (required.map fun n => Json.mkObj [
          ("name",toJson n.toString),("path",toJson (path parents root n))])),
        ("reachable_count",toJson seen.size)])
  unless rows.size > 0 && routes.size == checks.size do throwError "Empty/incomplete audit"
  IO.FS.writeFile "/private/tmp/CH2StructuralCompleteness/owned-axioms.json" (Json.arr rows).pretty
  IO.FS.writeFile "/private/tmp/CH2StructuralCompleteness/routes.json" (Json.arr routes).pretty
  logInfo m!"Passed all {rows.size} owned closures and {routes.size} required routes"

run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[
    (`Drk.Logicality.NativeArithmetic.traceSupported_derivation,
      `Concise.ConstructiveCompleteness.traceSupported_derivation),
    (`Drk.Logicality.NativeArithmetic.traceSupported_complete,
      `Concise.ConstructiveCompleteness.traceSupported_complete)]
  let mut rows : Array Json := #[]
  for (old, fresh) in pairs do
    let some a := env.find? old | throwError "Missing {old}"
    let some b := env.find? fresh | throwError "Missing {fresh}"
    unless exprJson a.type == exprJson b.type && a.levelParams == b.levelParams do
      throwError "Public type or universes changed beyond the inference constant: {old} / {fresh}"
    rows := rows.push (Json.mkObj [("old",toJson old.toString),("new",toJson fresh.toString),
      ("type",exprJson b.type),("universes",toJson (b.levelParams.map Name.toString)),
      ("equal_after_only_inference_replacement_and_binder_metadata_normalization",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2StructuralCompleteness/public-preservation.json" (Json.arr rows).pretty
  logInfo m!"Both original completeness types preserved with only the intended inference replacement"
end CompletenessAudit
