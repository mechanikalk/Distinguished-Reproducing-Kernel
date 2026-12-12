import Lean
import Concise.ConstructiveScopeCompleteness
import Concise.ConstructiveScopeBridge
import Concise.ConstructiveCodeChecker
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
  let roots := #[`Concise.ConstructiveScope.complete,`Concise.ConstructiveCompleteness.traceSupported_complete]
  let graph := buildGraph env roots
  let results := collectAll graph
  let reportDir : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/direct-scope/type-boundary-probe"
  -- Audit statement types separately from proof bodies at the new completeness boundary.
  -- Every type constant is checked both by the existing memo graph and Lean's collector.
  let typeEndpoints : Array Name := #[
    `Concise.ConstructiveScope.complete,
    `Concise.ConstructiveCompleteness.traceSupported_complete]
  let mut typeRows : Array Json := #[]
  for name in typeEndpoints do
    let some info := env.find? name | throwError "Missing completeness type endpoint {name}"
    let roots := info.type.getUsedConstants
    let mut memoized : Array Name := #[]
    let mut builtin : Array Name := #[]
    for dependency in roots do
      unless graph.nodes.contains dependency do
        throwError "Statement dependency absent from full axiom graph: {dependency}"
      for axiomName in sorted results dependency do
        unless memoized.contains axiomName do memoized := memoized.push axiomName
      for axiomName in (← collectAxioms dependency) do
        unless builtin.contains axiomName do builtin := builtin.push axiomName
    memoized := memoized.qsort Name.lt
    builtin := builtin.qsort Name.lt
    unless memoized == builtin do
      throwError "Statement type axiom mismatch at {name}"
    typeRows := typeRows.push (Json.mkObj [
      ("name", toJson name.toString),
      ("type_constants", toJson (roots.map Name.toString)),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (memoized.map Name.toString)),
      ("equal", toJson true)])
  IO.FS.writeFile (reportDir / "concise-completeness-type-axioms.json")
    (Json.pretty (Json.mkObj [("status", toJson "passed"),
      ("scope", toJson "Full declared-axiom closure of each statement type, separately from its proof body; built-in and memoized collectors agree."),
      ("rows", toJson typeRows)]))
  logInfo "Fresh statement-only builtin/memo comparison passed"
