import Lean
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
    if env.header.moduleNames[idx]! == `HamiltonianNormalization then names := names.push name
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
  IO.FS.writeFile "/private/tmp/CH2HamiltonianNormalization/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[(`Concise.HamiltonianNormalizationDraft.normalized_lift_ratio, #[`Concise.HamiltonianNormalizationDraft.normalized_scalar_ratio]), (`Concise.HamiltonianNormalizationDraft.source_normalized_lift_ratio, #[`Concise.HamiltonianNormalizationDraft.normalized_lift_ratio, `Concise.HamiltonianNormalizationDraft.sourceForm_smul, `Concise.HamiltonianNormalizationDraft.sign_sq, `Concise.HermitianCycles.signedHermitian]), (`Concise.HamiltonianNormalizationDraft.central_skewAdjoint, #[`Concise.HamiltonianNormalizationDraft.central_left_pairing, `Concise.HamiltonianNormalizationDraft.sourceForm_smul]), (`Concise.HamiltonianNormalizationDraft.central_residual_zero, #[`Concise.HamiltonianNormalizationDraft.central_left_pairing, `Concise.HamiltonianNormalizationDraft.central_vertical]), (`Concise.HamiltonianNormalizationDraft.base_is_normalized_lift, #[`Concise.HamiltonianNormalizationDraft.base_denominator, `Concise.HamiltonianNormalizationDraft.base_affine]), (`Concise.HamiltonianNormalizationDraft.printed_scalar_equality_false, #[`Concise.HamiltonianNormalizationDraft.base_pairing, `Concise.HamiltonianNormalizationDraft.base_ratio]), (`Concise.HamiltonianNormalizationDraft.normalized_counterexample, #[`Concise.HamiltonianNormalizationDraft.central_skewAdjoint, `Concise.HamiltonianNormalizationDraft.base_affine, `Concise.HamiltonianNormalizationDraft.base_legal, `Concise.HamiltonianNormalizationDraft.base_normalized, `Concise.HamiltonianNormalizationDraft.printed_scalar_equality_false])]
  let mut paths : Array Json := #[]
  for (root,required) in specs do
    let graph := buildGraph env #[root]
    for n in required do unless graph.nodes.contains n do throwError "Missing required route {root} → {n}"
    paths := paths.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),
      ("axioms",toJson ((sorted memo root).map Name.toString)),("nodes",toJson graph.nodes.size),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2HamiltonianNormalization/routes.json" (Json.arr paths).pretty
  IO.FS.writeFile "/private/tmp/CH2HamiltonianNormalization/graph-summary.json"
    (Json.mkObj [("nodes",toJson g.nodes.size),("edges",toJson g.edgeCount),("owned",toJson names.size),
      ("all_owned_builtin_memo_equal",toJson true)]).pretty
  logInfo m!"All {rows.size} owned declarations standard-axiom-only; builtin/memo exact; {paths.size} scalar/counterexample/scope routes passed"
set_option pp.universes true
#check @Concise.HamiltonianNormalizationDraft.normalized_scalar_ratio
#check @Concise.HamiltonianNormalizationDraft.normalized_lift_ratio
#check @Concise.HamiltonianNormalizationDraft.sign
#check @Concise.HamiltonianNormalizationDraft.sourceForm
#check @Concise.HamiltonianNormalizationDraft.sign_sq
#check @Concise.HamiltonianNormalizationDraft.sourceForm_coordinates
#check @Concise.HamiltonianNormalizationDraft.sourceForm_affine
#check @Concise.HamiltonianNormalizationDraft.sourceForm_smul
#check @Concise.HamiltonianNormalizationDraft.source_normalized_lift_ratio
#check @Concise.HamiltonianNormalizationDraft.SourceSkewAdjoint
#check @Concise.HamiltonianNormalizationDraft.central
#check @Concise.HamiltonianNormalizationDraft.central_vertical
#check @Concise.HamiltonianNormalizationDraft.central_left_pairing
#check @Concise.HamiltonianNormalizationDraft.central_skewAdjoint
#check @Concise.HamiltonianNormalizationDraft.central_residual_zero
#check @Concise.HamiltonianNormalizationDraft.base
#check @Concise.HamiltonianNormalizationDraft.base_affine
#check @Concise.HamiltonianNormalizationDraft.base_denominator
#check @Concise.HamiltonianNormalizationDraft.base_is_normalized_lift
#check @Concise.HamiltonianNormalizationDraft.base_legal
#check @Concise.HamiltonianNormalizationDraft.base_normalized
#check @Concise.HamiltonianNormalizationDraft.base_pairing
#check @Concise.HamiltonianNormalizationDraft.base_ratio
#check @Concise.HamiltonianNormalizationDraft.printed_scalar_equality_false
#check @Concise.HamiltonianNormalizationDraft.normalized_counterexample
