import Lean
import TraceInference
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
  let zeroRoots : Array Name := #[``TraceInferenceConstructive.infer,
    ``TraceInferenceConstructive.checkChildren, ``TraceInferenceConstructive.check]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `TraceInference do continue
    let axs ← collectAxioms name
    for a in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected bridge axiom {name}: {a}"
    if zeroRoots.contains name && !axs.isEmpty then
      throwError "Trace checker still has axioms {name}: {axs}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),("axioms",toJson (axs.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2CheckerFoundations/trace-owned.json" (Json.arr rows).pretty
  let graph := buildGraph env zeroRoots
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.inferTraceProof,
    `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.checkTraceProof,
    `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof,
    `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe,
    `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.numberFormula,
    `Drk.Logicality.NativeArithmetic.NativeFormula]
  for n in forbidden do
    if graph.nodes.contains n then throwError "Forbidden replacement dependency {n}"
  for n in #[``CheckerConstructiveBridge.inferNProofConstructive,
      ``Drk.Logicality.NativeArithmetic.closedValue, ``Drk.Logicality.NativeArithmetic.substituteNFormula,
      ``Drk.Logicality.NativeArithmetic.boundedAt] do
    unless graph.nodes.contains n do throwError "Missing actual replacement dependency {n}"
  IO.FS.writeFile "/private/tmp/CH2CheckerFoundations/trace-routes.json"
    (Json.mkObj [("roots",toJson (zeroRoots.map Name.toString)),("nodes",toJson graph.nodes.size),
      ("forbidden",toJson (forbidden.map Name.toString)),("all_three_zero_axioms",toJson true)]).pretty
  logInfo m!"Trace: {rows.size} owned declarations; all three executable roots []; old inference and semantics excluded"
#check TraceInferenceConstructive.infer_eq
#check TraceInferenceConstructive.children_eq
#check TraceInferenceConstructive.check_eq
#check TraceInferenceConstructive.accepted_exactly

open Drk.Logicality.NativeArithmetic TraceInferenceConstructive in
#eval check (.base (.eq (.refl (.lit 0)))) (.equal (.lit 0) (.lit 0))
open Drk.Logicality.NativeArithmetic TraceInferenceConstructive in
#eval check (.bounded 0 1 (.lit 1) (.equal (.ref 0) (.ref 0))
  [.base (.eq (.refl (.lit 0))), .base (.eq (.refl (.lit 1)))])
  (boundedAt 0 1 (.lit 1) (.equal (.ref 0) (.ref 0)))
open Drk.Logicality.NativeArithmetic TraceInferenceConstructive in
#eval check (.bounded 0 1 (.lit 1) (.equal (.ref 0) (.ref 0))
  [.base (.eq (.refl (.lit 0))), .base (.eq (.refl (.lit 0)))])
  (boundedAt 0 1 (.lit 1) (.equal (.ref 0) (.ref 0)))
