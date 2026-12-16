import Lean
import Concise.ConstructiveTraceChecker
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
  let specs : Array (Name × Array Name) := #[(`Concise.ConstructiveTreeChecker.checkClosed_eq, #[`Concise.ConstructiveTreeChecker.checkClosedConstructive, `Drk.Logicality.NativeArithmetic.checkClosed, `Concise.OptionLeafCore.checkEq]),
(`Concise.ConstructiveTreeChecker.checkClosedNe_eq, #[`Concise.ConstructiveTreeChecker.checkClosedNeConstructive, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Concise.OptionLeafCore.checkNe]),
(`Concise.ConstructiveTreeChecker.inferAProof_eq, #[`Concise.ConstructiveTreeChecker.inferAProofConstructive, `Drk.Logicality.NativeArithmetic.inferAProof, `Concise.ConstructiveTreeChecker.checkClosed_eq]),
(`Concise.ConstructiveTreeChecker.inferNProof_eq, #[`Concise.ConstructiveTreeChecker.inferNProofConstructive, `Drk.Logicality.NativeArithmetic.inferNProof, `Concise.ConstructiveTreeChecker.inferAProof_eq, `Concise.ConstructiveTreeChecker.checkClosedNe_eq]),
(`Concise.ConstructiveTreeChecker.accepted_exactly, #[`Concise.ConstructiveTreeChecker.checkNProofTreeConstructive, `Drk.Logicality.NativeArithmetic.inferNProof, `Concise.ConstructiveTreeChecker.inferNProof_eq]),
(`Concise.ConstructiveTraceChecker.infer_eq, #[`Concise.ConstructiveTraceChecker.infer, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Concise.ConstructiveTreeChecker.inferNProof_eq, `Drk.Logicality.NativeArithmetic.TraceProof.rec]),
(`Concise.ConstructiveTraceChecker.children_eq, #[`Concise.ConstructiveTraceChecker.checkChildren, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Concise.ConstructiveTraceChecker.infer_eq]),
(`Concise.ConstructiveTraceChecker.check_eq, #[`Concise.ConstructiveTraceChecker.check, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Concise.ConstructiveTraceChecker.infer_eq]),
(`Concise.ConstructiveTraceChecker.accepted_exactly, #[`Concise.ConstructiveTraceChecker.check, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Concise.ConstructiveTraceChecker.infer_eq])]
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]
  let mut rows : Array Json := #[]
  for (root,required) in specs do
    let graph := buildGraph env #[root]
    for n in required do
      unless graph.nodes.contains n do throwError "Missing bridge dependency {root} → {n}"
    for n in forbidden do
      if graph.nodes.contains n then throwError "Semantic shortcut in bridge {root} → {n}"
    for n in graph.axioms do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains n do
        throwError "Unexpected bridge axiom {root}: {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),("axioms",toJson (graph.axioms.map Name.toString)),
      ("nodes",toJson graph.nodes.size),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ConstructiveIntegration/equivalence-routes.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} universal bridge dependency routes passed"
