import Lean
import Concise
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command
namespace ResumableAxiomPrototype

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


def emit (sequence : Nat) (record : Json) : IO Unit := do
  let some eventPath ← IO.getEnv "RESUMABLE_AXIOM_EVENT_DIR" |
    throw <| IO.userError "Missing private event directory"
  let dir := System.FilePath.mk eventPath
  IO.FS.createDirAll dir
  let pending := dir / s!"{sequence}.pending"
  let final := dir / s!"{sequence}.json"
  IO.FS.writeFile pending record.compress
  IO.FS.rename pending final

def jsonNames (request : Json) (key : String) : Except String (Array Name) := do
  let values ← (← request.getObjVal? key).getArr?
  values.mapM fun value => do
    let s ← value.getStr?
    pure s.toName

run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unvalidated Lean toolchain"
  let env ← getEnv
  let mut publicNames : Array Name := #[]
  for (name, info) in env.constants.toList do
    if (Name.mkSimple "Concise").isPrefixOf name then
      match info with
      | .thmInfo _ => publicNames := publicNames.push name
      | _ => pure ()
  publicNames := publicNames.qsort Name.lt
  let mut modules : Array Json := #[]
  for moduleName in env.header.moduleNames do
    modules := modules.push <| Json.mkObj [("name",toJson moduleName.toString),
      ("olean",toJson (← findOLean moduleName).toString)]
  let inventory := Json.mkObj [("kind",toJson "inventory"),
    ("lean_version",toJson Lean.versionString),("lean_githash",toJson Lean.githash),
    ("names",toJson (publicNames.map Name.toString)),("modules",toJson modules)]
  emit 0 inventory
  let some requestPath ← IO.getEnv "RESUMABLE_AXIOM_REQUEST" | return
  let raw ← IO.FS.readFile requestPath
  let request ← match Json.parse raw with
    | .ok value => pure value
    | .error e => throwError "Invalid request: {e}"
  let expected ← match jsonNames request "expected_inventory" with
    | .ok value => pure value
    | .error e => throwError "Invalid inventory: {e}"
  unless (expected.qsort Name.lt) == publicNames do throwError "Compiled public inventory changed"
  let todo ← match jsonNames request "pending_names" with
    | .ok value => pure value
    | .error e => throwError "Invalid pending names: {e}"
  unless todo.all publicNames.contains do throwError "Pending name outside complete public inventory"
  let mut unique : NameHashSet := {}
  for name in todo do
    if unique.contains name then throwError "Duplicate pending theorem"
    unique := unique.insert name
  let binding ← match request.getObjValAs? String "binding_sha256" with
    | .ok value => pure value
    | .error e => throwError "Missing binding: {e}"
  let ackDirectory ← match request.getObjValAs? String "ack_directory" with
    | .ok value => pure (System.FilePath.mk value)
    | .error e => throwError "Missing acknowledgement directory: {e}"
  let graph := buildGraph env todo
  let memoized := collectAll graph
  let mut count := 0
  for name in todo do
    let builtin := (← Lean.collectAxioms name).qsort Name.lt
    let memo := sorted memoized name
    unless builtin == memo do throwError "Built-in/memo axiom disagreement at {name}"
    emit (count + 1) <| Json.mkObj [("kind",toJson "theorem"),("binding_sha256",toJson binding),
      ("name",toJson name.toString),("builtin_axioms",toJson (builtin.map Name.toString)),
      ("memoized_axioms",toJson (memo.map Name.toString)),("equal",toJson true)]
    let ackPath := ackDirectory / s!"{count}.json"
    let mut acknowledged := false
    for _ in [:3000] do
      if ← ackPath.pathExists then
        acknowledged := true
        break
      IO.sleep 10
    unless acknowledged do throwError "Durable-commit acknowledgement timeout at {name}"
    let ack ← match Json.parse (← IO.FS.readFile ackPath) with
      | .ok value => pure value
      | .error e => throwError "Invalid acknowledgement: {e}"
    unless ack.getObjValAs? String "name" == .ok name.toString &&
        ack.getObjValAs? String "binding_sha256" == .ok binding do
      throwError "Wrong durable-commit acknowledgement at {name}"
    count := count + 1
  emit (count + 1) <| Json.mkObj [("kind",toJson "complete"),("binding_sha256",toJson binding),
    ("queried_count",toJson count)]
end ResumableAxiomPrototype
