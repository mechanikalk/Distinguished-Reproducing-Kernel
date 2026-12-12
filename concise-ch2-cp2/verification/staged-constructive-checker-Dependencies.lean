import Lean
import Drk.Papers.Logicality.TraceProofCoding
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
  let roots : Array Name := #[`Drk.Logicality.NativeArithmetic.closedValue, `Drk.Logicality.NativeArithmetic.substituteA, `Drk.Logicality.NativeArithmetic.substituteEquation, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosed._sparseCasesOn_1, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof._mutual._proof_1, `Drk.Logicality.NativeArithmetic.encodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceProof._mutual._proof_1, `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceProof._mutual._proof_1, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.encodeATerm, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.encodeNFormula, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.instDecidableEqATerm, `Drk.Logicality.NativeArithmetic.instDecidableEqNFormula, `Nat.pair, `Nat.unpair, `Nat.unpair_left_le, `Nat.unpair_right_le]
  let graph := buildGraph env roots
  let results := collectAll graph
  let mut rows : Array Json := #[]
  for n in roots do
    unless env.contains n do throwError "Missing root {n}"
    let axs := sorted results n
    let mut paths : Array Json := #[]
    for a in axs do
      let p := pathTo graph n a
      if p.isEmpty then throwError "Missing dependency path {n} -> {a}"
      paths := paths.push (Json.mkObj [("axiom",toJson a.toString),("path",toJson (p.map Name.toString))])
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (axs.map Name.toString)),("paths",Json.arr paths)])
  IO.FS.writeFile "/private/tmp/CH2CheckerFoundations/inherited-paths.json" (Json.arr rows).pretty
  logInfo m!"Exported {rows.size} exact roots across {graph.nodes.size} dependency nodes"
