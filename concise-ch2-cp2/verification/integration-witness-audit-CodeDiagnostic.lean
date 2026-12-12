import Lean
import Concise.CubicCertificate
import Concise.ProductSolution
import Concise.CompatibleCertificate
import Concise.IncidenceSolution
import Concise.SignedIncidenceSolution
import Concise.FieldIncidenceSolution
import Concise.ProjectionSolution
import Concise.PowerCertificateSemantics
import Concise.ProjectorCertificateSemantics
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
  let roots : Array Name := #[`Concise.CubicCertificate.certificateCode, `Concise.ProductSolution.code, `Concise.ProductSolution.jointCode, `Concise.CompatibleCertificate.code, `Concise.IncidenceSolution.jointCode, `Concise.SignedIncidenceSolution.jointCode, `Concise.FieldIncidenceSolution.jointCode, `Concise.ProjectionSolution.code, `Concise.PowerCertificateSemantics.code, `Concise.ProjectorCertificateSemantics.code]
  let mut rows : Array Json := #[]
  for root in roots do
    let g := buildGraph env #[root]
    let axs ← collectAxioms root
    let mut paths : Array Json := #[]
    for ax in axs do
      paths := paths.push (Json.mkObj [("axiom",toJson ax.toString),("path",toJson ((pathTo g root ax).map Name.toString))])
    rows := rows.push (Json.mkObj [("root",toJson root.toString),("nodes",toJson g.nodes.size),
      ("axioms",toJson (axs.map Name.toString)),("axiom_paths",Json.arr paths)])
  IO.FS.writeFile "/private/tmp/CH2WitnessAudit/code-diagnostic.json" (Json.arr rows).pretty
  logInfo "Diagnostic only: recorded all10code axioms and actual paths; this does not override the strict gate."
