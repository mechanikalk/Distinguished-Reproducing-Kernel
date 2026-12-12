import Lean
import Concise.HamiltonianNormalization
import HamiltonianNormalization
set_option maxHeartbeats 0
namespace ConciseAuditMemo

open Lean

structure Node where
  dependencies : Array Name
  isAxiom : Bool
  kind : String

def direct (env : Environment) (name : Name) : Node :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => ⟨v.type.getUsedConstants, true, "axiom"⟩
  | some (.defnInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "definition"⟩
  | some (.thmInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "theorem"⟩
  | some (.opaqueInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "opaque"⟩
  | some (.quotInfo _) => ⟨#[], false, "quotient"⟩
  | some (.ctorInfo v) => ⟨v.type.getUsedConstants, false, "constructor"⟩
  | some (.recInfo v) => ⟨v.type.getUsedConstants, false, "recursor"⟩
  | some (.inductInfo v) => ⟨v.type.getUsedConstants ++ v.ctors.toArray, false, "inductive"⟩
  | none => ⟨#[], false, "missing"⟩

structure Graph where
  nodes : NameMap Node := {}
  reverse : NameMap (Array Name) := {}
  names : Array Name := #[]
  axioms : Array Name := #[]
  edgeCount : Nat := 0

def buildGraph (env : Environment) (roots : Array Name) : Graph := Id.run do
  let mut graph : Graph := {}
  let mut pending := roots
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if graph.nodes.contains name then continue
    let node := direct env name
    graph := { graph with
      nodes := graph.nodes.insert name node
      names := graph.names.push name
      axioms := if node.isAxiom then graph.axioms.push name else graph.axioms
      edgeCount := graph.edgeCount + node.dependencies.size }
    for dependency in node.dependencies do
      let parents := (graph.reverse.find? dependency).getD #[]
      graph := { graph with reverse := graph.reverse.insert dependency (parents.push name) }
      pending := pending.push dependency
  return graph

def collectAll (graph : Graph) : NameMap (Array Name) := Id.run do
  let mut results : NameMap (Array Name) := {}
  for axiomName in graph.axioms do
    let mut visited : NameHashSet := {}
    let mut pending := #[axiomName]
    let mut cursor := 0
    while cursor < pending.size do
      let name := pending[cursor]!
      cursor := cursor + 1
      if visited.contains name then continue
      visited := visited.insert name
      let previous := (results.find? name).getD #[]
      results := results.insert name (previous.push axiomName)
      pending := pending ++ (graph.reverse.find? name).getD #[]
  return results

def sorted (results : NameMap (Array Name)) (name : Name) : Array Name :=
  ((results.find? name).getD #[]).qsort Name.lt


def pathTo (g : Graph) (root target : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut queue : Array (Name × Array Name) := #[(root, #[root])]
  let mut cursor := 0
  while cursor < queue.size do
    let (n,path) := queue[cursor]!
    cursor := cursor + 1
    if n == target then return path
    if seen.contains n then continue
    seen := seen.insert n
    for dep in ((g.nodes.find? n).getD ⟨#[],false,"missing"⟩).dependencies do
      queue := queue.push (dep,path.push dep)
  return #[]
end ConciseAuditMemo
open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `Concise.HamiltonianNormalization then names := names.push name
  unless names.size > 0 do throwError "No owned declarations"
  let g := buildGraph env names
  let memo := collectAll g
  let mut rows : Array Json := #[]
  for name in names do
    let axs := (← collectAxioms name).qsort Name.lt
    unless axs == sorted memo name do throwError "Memo/builtin discrepancy {name}"
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {name}: {ax}"
    let some info := env.checked.get.find? name | throwError "Missing {name}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("axioms",toJson (axs.map Name.toString)),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other"))])
  IO.FS.writeFile "/private/tmp/CH2HamiltonianIntegration/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[(`Concise.HamiltonianNormalization.normalized_lift_ratio, #[`Concise.HamiltonianNormalization.normalized_scalar_ratio]), (`Concise.HamiltonianNormalization.source_normalized_lift_ratio, #[`Concise.HamiltonianNormalization.normalized_lift_ratio, `Concise.HamiltonianNormalization.sourceForm_smul, `Concise.HamiltonianNormalization.sign_sq, `Concise.HermitianCycles.signedHermitian]), (`Concise.HamiltonianNormalization.central_skewAdjoint, #[`Concise.HamiltonianNormalization.central_left_pairing, `Concise.HamiltonianNormalization.sourceForm_smul]), (`Concise.HamiltonianNormalization.central_residual_zero, #[`Concise.HamiltonianNormalization.central_left_pairing, `Concise.HamiltonianNormalization.central_vertical]), (`Concise.HamiltonianNormalization.base_is_normalized_lift, #[`Concise.HamiltonianNormalization.base_denominator, `Concise.HamiltonianNormalization.base_affine]), (`Concise.HamiltonianNormalization.printed_scalar_equality_false, #[`Concise.HamiltonianNormalization.base_pairing, `Concise.HamiltonianNormalization.base_ratio]), (`Concise.HamiltonianNormalization.normalized_counterexample, #[`Concise.HamiltonianNormalization.central_skewAdjoint, `Concise.HamiltonianNormalization.base_affine, `Concise.HamiltonianNormalization.base_legal, `Concise.HamiltonianNormalization.base_normalized, `Concise.HamiltonianNormalization.printed_scalar_equality_false])]
  let mut paths : Array Json := #[]
  for (root,required) in specs do
    let graph := buildGraph env #[root]
    for n in required do unless graph.nodes.contains n do throwError "Missing required route {root} → {n}"
    paths := paths.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),
      ("axioms",toJson ((sorted memo root).map Name.toString)),("nodes",toJson graph.nodes.size),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2HamiltonianIntegration/routes.json" (Json.arr paths).pretty
  IO.FS.writeFile "/private/tmp/CH2HamiltonianIntegration/graph-summary.json"
    (Json.mkObj [("nodes",toJson g.nodes.size),("edges",toJson g.edgeCount),("owned",toJson names.size),
      ("all_owned_builtin_memo_equal",toJson true)]).pretty
  logInfo m!"All {rows.size} owned declarations standard-axiom-only; builtin/memo exact; {paths.size} scalar/counterexample/scope routes passed"
set_option pp.universes true
#check @Concise.HamiltonianNormalization.normalized_scalar_ratio
#check @Concise.HamiltonianNormalization.normalized_lift_ratio
#check @Concise.HamiltonianNormalization.sign
#check @Concise.HamiltonianNormalization.sourceForm
#check @Concise.HamiltonianNormalization.sign_sq
#check @Concise.HamiltonianNormalization.sourceForm_coordinates
#check @Concise.HamiltonianNormalization.sourceForm_affine
#check @Concise.HamiltonianNormalization.sourceForm_smul
#check @Concise.HamiltonianNormalization.source_normalized_lift_ratio
#check @Concise.HamiltonianNormalization.SourceSkewAdjoint
#check @Concise.HamiltonianNormalization.central
#check @Concise.HamiltonianNormalization.central_vertical
#check @Concise.HamiltonianNormalization.central_left_pairing
#check @Concise.HamiltonianNormalization.central_skewAdjoint
#check @Concise.HamiltonianNormalization.central_residual_zero
#check @Concise.HamiltonianNormalization.base
#check @Concise.HamiltonianNormalization.base_affine
#check @Concise.HamiltonianNormalization.base_denominator
#check @Concise.HamiltonianNormalization.base_is_normalized_lift
#check @Concise.HamiltonianNormalization.base_legal
#check @Concise.HamiltonianNormalization.base_normalized
#check @Concise.HamiltonianNormalization.base_pairing
#check @Concise.HamiltonianNormalization.base_ratio
#check @Concise.HamiltonianNormalization.printed_scalar_equality_false
#check @Concise.HamiltonianNormalization.normalized_counterexample

namespace HamiltonianPreservation
open Lean Elab Command
def renamed (n : Name) : Name :=
  let n := n.replacePrefix `Concise.HamiltonianNormalizationDraft `Concise.HamiltonianNormalization
  n.replacePrefix `_private.HamiltonianNormalization `_private.Concise.HamiltonianNormalization

def renameExpr (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renamed n) us)
    | .lam n ty body bi => if renamed n == n then none else some (.lam (renamed n) ty body bi)
    | .forallE n ty body bi => if renamed n == n then none else some (.forallE (renamed n) ty body bi)
    | .letE n ty val body nondep => if renamed n == n then none else some (.letE (renamed n) ty val body nondep)
    | _ => none) e

def body (i : ConstantInfo) : Option Expr :=
  match i with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  let mut targetCount := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `Concise.HamiltonianNormalization then
      targetCount := targetCount + 1
  for (name, oldInfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `HamiltonianNormalization do continue
    let canonical := renamed name
    let some newInfo := env.checked.get.find? canonical | throwError "Missing canonical {canonical}"
    let some newIdx := env.getModuleIdxFor? canonical | throwError "Missing owner {canonical}"
    unless env.header.moduleNames[newIdx]! == `Concise.HamiltonianNormalization do
      throwError "Wrong canonical owner {canonical}"
    unless oldInfo.levelParams == newInfo.levelParams do throwError "Changed levels {name}"
    unless renameExpr oldInfo.type == newInfo.type do throwError "Changed raw type {name}"
    unless (body oldInfo).map renameExpr == body newInfo do throwError "Changed raw body {name}"
    let axs ← collectAxioms canonical
    let oldaxs ← collectAxioms name
    unless axs.qsort Name.lt == oldaxs.qsort Name.lt do throwError "Changed axiom set {name}"
    rows := rows.push (Json.mkObj [("old",toJson name.toString),("canonical",toJson canonical.toString),
      ("raw_type_equal_after_rename",toJson true),("raw_body_equal_after_rename",toJson true),
      ("level_parameters_equal",toJson true),("axioms_equal",toJson true)])
  unless rows.size == targetCount && targetCount == 29 do
    throwError "Owned census differs: {rows.size} versus {targetCount}"
  IO.FS.writeFile "/private/tmp/CH2HamiltonianIntegration/compiled-preservation.json" (Json.arr rows).pretty
  logInfo m!"Preserved every type/body/universe/axiom set of {rows.size} owned declarations"
end HamiltonianPreservation
