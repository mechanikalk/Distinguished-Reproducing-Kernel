import Lean
import Concise.ConstructiveScopeLegacy
import Concise.ConstructiveCompleteness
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
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `Concise.ConstructiveScopeLegacy then some n else none).toArray.qsort Name.lt
  let oldName := `Concise.ConstructiveCompleteness.traceSupported_complete
  let newName := `Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs
  let some oldInfo := env.find? oldName | throwError "Missing old endpoint"
  let some newInfo := env.find? newName | throwError "Missing new endpoint"
  unless oldInfo.type == newInfo.type do throwError "Original completeness raw type changed"
  unless oldInfo.levelParams == newInfo.levelParams do throwError "Universe parameters changed"
  let graph := buildGraph env names
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes == sorted memo n do throwError "Memo mismatch {n}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
      ("axioms",toJson (axes.map Name.toString))]
  let required := #[`Concise.ConstructiveScope.complete,
    `Concise.ConstructiveScope.formulaClosed_legacy,`Concise.ConstructiveScope.traceSupported_legacy]
  for n in required do
    unless !(pathTo graph newName n).isEmpty do throwError "Missing required {n}"
  let forbidden := #[oldName,`Drk.Logicality.NativeArithmetic.traceSupported_complete,
    `Drk.Logicality.NativeArithmetic.traceSupported_derivation]
  for root in names do
    for n in forbidden do
      unless (pathTo graph root n).isEmpty do throwError "Legacy completeness used {root} {n}"
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/direct-scope/legacy-domain-audit.json" (Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson names.size),("owned",toJson rows),
    ("raw_original_type_equal",toJson true),("universe_params_equal",toJson true),
    ("builtin_memo_equal",toJson true),("old_completeness_excluded",toJson true)])
  logInfo m!"Legacy domain audit passed {names.size} owned; original raw type preserved"
