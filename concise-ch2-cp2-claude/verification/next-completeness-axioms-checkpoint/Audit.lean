import Lean
import Candidate
import Concise.ConstructiveWitness
set_option maxHeartbeats 0
open Lean Elab Command
namespace NextCompletenessAudit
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

def normName (n : Name) : Name := n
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

def reachableAvoiding (env : Environment) (root cut : Name) : NameHashSet × NameMap Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut parents : NameMap Name := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor+1
    if seen.contains name then continue
    seen := seen.insert name
    if name == cut then continue
    for child in direct env name do
      unless parents.contains child || child == root do parents := parents.insert child name
      pending := pending.push child
  return (seen,parents)

run_cmd do
  let env ← getEnv
  let forbidden := #[
    `Drk.Logicality.NativeArithmetic.traceSupported_complete,
    `Drk.Logicality.NativeArithmetic.traceSupported_derivation,
    `Drk.Logicality.NativeArithmetic.inferTraceProof,
    `Drk.Logicality.NativeArithmetic.checkTraceChildren,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode,
    `Drk.Logicality.NativeArithmetic.decodeTraceProof,
    `Drk.Logicality.NativeArithmetic.decodeNFormula,
    `Concise.ConstructiveTraceChecker.infer_eq,
    `Concise.ConstructiveTraceChecker.children_eq,
    `Concise.ConstructiveTraceChecker.check_eq,
    `Concise.ConstructiveTraceChecker.accepted_exactly,
    `Concise.ConstructiveCompleteness.infer_closed_of_values,
    `Concise.ConstructiveCompleteness.children_from_derivations,
    `Concise.ConstructiveCompleteness.traceSupported_derivation,
    `Concise.ConstructiveCompleteness.traceSupported_complete,
    `sorryAx]
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless #[`Helpers, `Candidate].contains env.header.moduleNames[idx]! do continue
    let axes ← collectAxioms name
    let (seen,parents) := reachable env name
    for n in forbidden do
      if seen.contains n then throwError "Forbidden old proof route {name} -> {n}"
    for ax in axes do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do throwError "Unexpected axiom {ax}"
    let (cut,cutParents) := reachableAvoiding env name `Drk.Logicality.NativeArithmetic.number_boundedAt
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("owner",toJson env.header.moduleNames[idx]!.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axes.qsort Name.lt |>.map Name.toString)),
      ("axiom_paths",Json.arr (axes.map fun ax => Json.mkObj [("axiom",toJson ax.toString),("path",toJson (path parents name ax))])),
      ("reachable_count",toJson seen.size),
      ("choice_reachable_without_number_boundedAt_body",toJson (cut.contains ``Classical.choice)),
      ("choice_path_avoiding_number_boundedAt",toJson (if cut.contains ``Classical.choice then path cutParents name ``Classical.choice else #[])),
      ("reaches_erase_insert_eq_erase",toJson (seen.contains `Finset.erase_insert_eq_erase))])
  IO.FS.writeFile "/private/tmp/CH2NextCompletenessAxioms/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations without old proof routes"

run_cmd do
  let env ← getEnv
  let names := #[`Drk.Logicality.NativeArithmetic.closedValue_of_termRegisters_eq_empty,
    `Drk.Logicality.NativeArithmetic.formulaRegisters_substituteNFormula,
    `Drk.Logicality.NativeArithmetic.traceSupported_substitute,
    `Drk.Logicality.NativeArithmetic.traceSupported_sound,
    `Drk.Logicality.NativeArithmetic.number_boundedAt,
    `Drk.Logicality.NativeArithmetic.number_lessAt_closed]
  let mut rows : Array Json := #[]
  for n in names do
    let axs ← collectAxioms n
    let (_,parents) := reachable env n
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (axs.map Name.toString)),
      ("axiom_paths",Json.arr (axs.map fun ax => Json.mkObj [("axiom",toJson ax.toString),("path",toJson (path parents n ax))]))])
  IO.FS.writeFile "/private/tmp/CH2NextCompletenessAxioms/imported-boundary.json" (Json.arr rows).pretty

run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[
    (`Concise.ConstructiveCompleteness.infer_closed_of_values, `Concise.NextCompletenessAxiomsDraft.infer_closed_of_values),
    (`Concise.ConstructiveCompleteness.children_from_derivations, `Concise.NextCompletenessAxiomsDraft.children_from_derivations),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation, `Concise.NextCompletenessAxiomsDraft.traceSupported_derivation),
    (`Concise.ConstructiveCompleteness.traceSupported_complete, `Concise.NextCompletenessAxiomsDraft.traceSupported_complete)]
  let mut rows : Array Json := #[]
  for (old,fresh) in pairs do
    let some a := env.find? old | throwError "Missing {old}"
    let some b := env.find? fresh | throwError "Missing {fresh}"
    unless exprJson a.type == exprJson b.type && a.levelParams == b.levelParams do throwError "Changed type/universes: {fresh}"
    rows := rows.push (Json.mkObj [("old",toJson old.toString),("new",toJson fresh.toString),("type",exprJson b.type),("preserved",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2NextCompletenessAxioms/public-preservation.json" (Json.arr rows).pretty
  logInfo m!"Preserved all four public theorem types/universes"
end NextCompletenessAudit
