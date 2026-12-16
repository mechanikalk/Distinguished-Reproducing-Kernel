import Lean
import Concise.ConstructiveCompleteness
import Concise.ConstructiveWitness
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
  for (n,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    if env.header.moduleNames[idx]! == `Concise.ConstructiveCompleteness then names := names.push n
  let expected : Array (Name × Array Name) := #[(`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_6, #[`propext, `Quot.sound]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_4, #[`propext, `Quot.sound]),
    (`Concise.ConstructiveCompleteness.children_from_derivations, #[]),
    (`Concise.ConstructiveCompleteness.traceSupported_complete, #[`propext, `Classical.choice, `Quot.sound]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_5, #[`propext, `Quot.sound]),
    (`Concise.ConstructiveCompleteness.infer_closed_of_values, #[]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation, #[`propext, `Classical.choice, `Quot.sound]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_3, #[`propext, `Quot.sound]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_2, #[`propext, `Quot.sound]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation._simp_1_1, #[`propext, `Classical.choice, `Quot.sound])]
  unless names.size == expected.size && expected.all (fun pair => names.contains pair.1) do
    throwError "Unexpected complete module ownership {names.size}"
  let graph := buildGraph env names
  for n in graph.names do
    if (direct env n).kind == "missing" then throwError "Missing dependency {n}"
  let memo := collectAll graph
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number, `Concise.ConstructiveTreeChecker.checkClosed_eq, `Concise.ConstructiveTreeChecker.checkClosedNe_eq, `Concise.ConstructiveTreeChecker.inferAProof_eq, `Concise.ConstructiveTreeChecker.inferNProof_eq, `Concise.ConstructiveTraceChecker.infer_eq, `Concise.ConstructiveTraceChecker.children_eq, `Concise.ConstructiveTraceChecker.check_eq, `Concise.ConstructiveTraceChecker.accepted_exactly, `Concise.ConstructiveCodecs.checkTraceProofCode, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveWitness.check_encoded, `sorryAx]
  for n in forbidden do
    unless (env.find? n).isSome do throwError "Unknown forbidden name {n}"
  let mut owned : Array Json := #[]
  let mut raw : Array Json := #[]
  let mut guards : Array Json := #[]
  for (n, wanted) in expected do
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes == sorted memo n && axes == wanted.qsort Name.lt do throwError "Wrong axiom set {n}: {axes}"
    let some info := env.find? n | throwError "Missing owned declaration {n}"
    unless (direct env n).kind == "theorem" do throwError "Changed owned kind {n}"
    let body := match info with
      | .thmInfo v => reprStr v.value
      | _ => ""
    owned := owned.push (Json.mkObj [("name",toJson n.toString),("module",toJson "Concise.ConstructiveCompleteness"),
      ("kind",toJson (direct env n).kind),("axioms",toJson (axes.map Name.toString)),("builtin_memo_equal",toJson true)])
    raw := raw.push (Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
      ("universes",toJson (info.levelParams.map Name.toString)),("type",toJson (reprStr info.type)),("body",toJson body)])
    let g := buildGraph env #[n]
    for bad in forbidden do
      if g.names.contains bad then throwError "Old proof route {n} -> {bad}"
    guards := guards.push (Json.mkObj [("root",toJson n.toString),("forbidden",toJson (forbidden.map Name.toString)),
      ("reachable_count",toJson g.names.size),("passed",toJson true)])
  let checks : Array (Name × Array Name) := #[(`Concise.ConstructiveCompleteness.children_from_derivations, #[`Concise.ConstructiveTraceChecker.checkChildren, `Concise.ConstructiveTraceChecker.infer]),
    (`Concise.ConstructiveCompleteness.traceSupported_complete, #[`Concise.ConstructiveCompleteness.traceSupported_derivation, `Drk.Logicality.NativeArithmetic.traceSupported_sound, `Concise.ConstructiveCompleteness.children_from_derivations]),
    (`Concise.ConstructiveCompleteness.infer_closed_of_values, #[`Concise.ConstructiveTraceChecker.infer, `Drk.Logicality.NativeArithmetic.closedValue]),
    (`Concise.ConstructiveCompleteness.traceSupported_derivation, #[`Concise.ConstructiveCompleteness.children_from_derivations, `Concise.ConstructiveCompleteness.infer_closed_of_values, `Concise.ConstructiveTreeChecker.inferAProofConstructive, `Concise.ConstructiveTreeChecker.inferNProofConstructive, `Concise.ConstructiveTraceChecker.infer, `Concise.ConstructiveTraceChecker.checkChildren, `Concise.ConstructiveSoundness.formula_substitution, `Drk.Logicality.NativeArithmetic.number_boundedAt])]
  let mut routes : Array Json := #[]
  for (root, required) in checks do
    let g := buildGraph env #[root]
    let mut paths : Array Json := #[]
    for n in required do
      let path := pathTo g root n
      unless !path.isEmpty do throwError "Missing required route {root} -> {n}"
      paths := paths.push (Json.mkObj [("name",toJson n.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),
      ("forbidden",toJson (forbidden.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ChildCompletenessIntegration/owned-axioms.json" (Json.arr owned).pretty
  IO.FS.writeFile "/private/tmp/CH2ChildCompletenessIntegration/candidate-owned-types-bodies.json" (Json.arr raw).pretty
  IO.FS.writeFile "/private/tmp/CH2ChildCompletenessIntegration/owned-forbidden-routes.json" (Json.arr guards).pretty
  IO.FS.writeFile "/private/tmp/CH2ChildCompletenessIntegration/routes.json" (Json.arr routes).pretty
  IO.FS.writeFile "/private/tmp/CH2ChildCompletenessIntegration/memo-validation.json" (Json.mkObj [
    ("validated_roots",toJson expected.size),("graph_nodes",toJson graph.names.size),
    ("graph_edges",toJson graph.edgeCount),("graph_axioms",toJson (graph.axioms.map Name.toString)),
    ("builtin_comparisons",toJson expected.size),("all_equal",toJson true)]).pretty
  logInfo m!"Passed {owned.size} owned builtin/memo axiom checks; four completeness routes; raw export complete"
