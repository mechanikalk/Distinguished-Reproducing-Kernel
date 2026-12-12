import Lean
import Concise.SolutionMembership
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
  let member := ``Concise.SolutionMembership.ProofMember
  let memberGraph := buildGraph env #[member]
  let encoders : Array Name := #[`Drk.Logicality.NativeArithmetic.encodeATerm,
    `Drk.Logicality.NativeArithmetic.encodeEquation, `Drk.Logicality.NativeArithmetic.encodeNFormula,
    `Drk.Logicality.NativeArithmetic.encodeAProof, `Drk.Logicality.NativeArithmetic.encodeNProof,
    `Drk.Logicality.NativeArithmetic.encodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceChildren,
    `Nat.pair, `Nat.unpair]
  let encoderGraph := buildGraph env encoders
  let encoderResults := collectAll encoderGraph
  let mut encoderRows : Array Json := #[]
  for n in encoders do
    let axs := (← collectAxioms n).qsort Name.lt
    unless axs == sorted encoderResults n do throwError "Memo mismatch {n}"
    let mut paths : Array Json := #[]
    for ax in axs do
      let path := pathTo encoderGraph n ax
      unless !path.isEmpty do throwError "No axiom path {n} → {ax}"
      paths := paths.push (Json.mkObj [("axiom",toJson ax.toString),("path",toJson (path.map Name.toString))])
    let reachable := memberGraph.nodes.contains n
    let memberPath := pathTo memberGraph member n
    unless reachable == !memberPath.isEmpty do throwError "Reachability inconsistency {n}"
    encoderRows := encoderRows.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (axs.map Name.toString)),
      ("reachable_from_ProofMember",toJson reachable),("membership_path",toJson (memberPath.map Name.toString)),
      ("axiom_paths",Json.arr paths)])
  IO.FS.writeFile "/private/tmp/CH2EncoderAssessment/encoders.json" (Json.arr encoderRows).pretty
  let memberAxioms := (← collectAxioms member).qsort Name.lt
  let memberResults := collectAll memberGraph
  unless memberAxioms == sorted memberResults member do throwError "Membership memo mismatch"
  let mut memberPaths : Array Json := #[]
  for ax in memberAxioms do
    memberPaths := memberPaths.push (Json.mkObj [("axiom",toJson ax.toString),
      ("path",toJson ((pathTo memberGraph member ax).map Name.toString))])
  let localEncoderNames := memberGraph.names.filter fun n =>
    n.toString.startsWith "Drk.Logicality.NativeArithmetic.encode"
  let packet := `Drk.Logicality.NativeArithmetic.traceCertificatePacket
  let packetGraph := buildGraph env #[packet]
  let witness := ``Concise.SolutionMembership.supported_source_iff
  let witnessGraph := buildGraph env #[witness]
  let traceEncoder := `Drk.Logicality.NativeArithmetic.encodeTraceProof
  let oldRaw := `Drk.Logicality.NativeArithmetic.checkTraceProofCode
  unless !memberGraph.nodes.contains oldRaw do throwError "Old raw checker still in current membership definition"
  unless memberGraph.nodes.contains `Concise.ConstructiveCodecs.checkTraceProofCode do
    throwError "New raw checker missing from membership"
  unless memberGraph.nodes.contains `Concise.ConstructiveStoredFormula.reproductiveHolds do
    throwError "New stored predicate missing from membership"
  IO.FS.writeFile "/private/tmp/CH2EncoderAssessment/membership.json"
    (Json.mkObj [("root",toJson member.toString),("nodes",toJson memberGraph.nodes.size),
      ("axioms",toJson (memberAxioms.map Name.toString)),("axiom_paths",Json.arr memberPaths),
      ("all_local_encoder_declarations",toJson (localEncoderNames.map Name.toString)),
      ("packet_reaches_trace_encoder",toJson (packetGraph.nodes.contains traceEncoder)),
      ("supported_source_iff_trace_encoder_path",toJson ((pathTo witnessGraph witness traceEncoder).map Name.toString)),
      ("updated_membership_implementation_confirmed",toJson true)]).pretty
  logInfo m!"{encoders.size} encoder/pairing roots exactly builtin-validated; membership graph {memberGraph.nodes.size} nodes"
