import Lean
import Concise.ConstructiveScopeBridge
import Concise.ConstructiveCompleteness
import Concise.ConstructiveScopeLegacy
import Concise.ConstructiveCodeChecker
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
def pathAvoiding (g : Graph) (root target excluded : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut queue : Array (Name × Array Name) := #[(root, #[root])]
  let mut cursor := 0
  while cursor < queue.size do
    let (n,path) := queue[cursor]!
    cursor := cursor + 1
    if n == target then return path
    if n == excluded || seen.contains n then continue
    seen := seen.insert n
    for dep in ((g.nodes.find? n).getD ⟨#[],false,"missing"⟩).dependencies do
      queue := queue.push (dep,path.push dep)
  return #[]
end ConciseAuditMemo

open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.ConstructiveCompleteness,`Concise.SolutionMembership]
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  unless names.size == 22 do throwError "Wrong replacement ownership"
  let expected : Array (Name × Array Name) := #[(`Concise.ConstructiveCompleteness.children_from_derivations,#[]),(`Concise.ConstructiveCompleteness.infer_closed_of_values,#[]),(`Concise.ConstructiveCompleteness.traceSupported_complete,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.ConstructiveCompleteness.traceSupported_derivation,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.ProofMember,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.checker_solution_iff,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_checked,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_constructive_iff,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_four_returns,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_history,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_iff,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_legacy_iff,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_reproduces,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_sound,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_source_sections,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.reproductiveHolds_constructive_packet_iff,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.storedHolds_constructive_packet,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.supported_solution_iff,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.supported_source_iff,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.ProofMember.eq_1,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.proofMember_legacy_iff._simp_1_2,#[`propext,`Classical.choice,`Quot.sound]),(`Concise.SolutionMembership.storedHolds_constructive_packet.match_1_1,#[])]
  unless (names.filter (·.toString.startsWith "Concise.ConstructiveCompleteness.")).size == 4 do throwError "Wrong compatibility count"
  for retired in #[`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_2,`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_3,`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_4,`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_5,`Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_6,`Concise.ConstructiveCompleteness.traceSupported_derivation._simp_1_1] do
    if (env.find? retired).isSome then throwError "Retired auxiliary survives {retired}"
  let graph := buildGraph env names
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes == sorted memo n do throwError "Builtin/memo mismatch {n}"
    let some old := expected.find? (fun r => r.1 == n) | throwError "Unexpected replacement owner {n}"
    unless axes == old.2.qsort Name.lt do throwError "Changed axiom set {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("module",toJson env.header.moduleNames[idx]!.toString),
      ("kind",toJson (direct env n).kind),("axioms",toJson (axes.map Name.toString))]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-concise-compatibility/reverse-import/owned-audit.json" (Json.pretty <| Json.mkObj [("status",toJson "passed"),("owned_count",toJson names.size),
    ("all_builtin_memo_equal",toJson true),("all_original_axiom_sets_preserved",toJson true),("rows",toJson rows)])
  logInfo m!"Replacement axiom audit passed {names.size} declarations"
