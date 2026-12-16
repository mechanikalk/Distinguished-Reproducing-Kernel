import NativeQuadranceCore
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeGeometryCoreAudit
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



end NativeGeometryCoreAudit

open Lean Elab Command NativeGeometryCoreAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected Lean version"
  let env ← getEnv
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-geometry/core"
  let mut owned : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if #[`NativeGeometryCore, `NativeQuadranceCore].contains env.header.moduleNames[idx]! then
      owned := owned.push name
  owned := owned.qsort Name.lt
  unless !owned.isEmpty do throwError "Empty core inventory"
  let graph := buildGraph env owned
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  let mut bad : Array Name := #[]
  for name in owned do
    let builtin := (← collectAxioms name).qsort Name.lt
    let cached := sorted memo name
    unless builtin == cached do throwError "Builtin/memo mismatch {name}"
    unless builtin.isEmpty do bad := bad.push name
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString), ("kind", toJson (direct env name).kind),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
  let imported := env.header.moduleNames.map Name.toString
  unless imported.all (fun name => !name.startsWith "Mathlib" && !name.startsWith "Concise.") do
    throwError "Unexpected mathematical imports"
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status", toJson (if bad.isEmpty then "passed" else "failed-nonempty-axioms")), ("owned_count", toJson owned.size), ("rows", Json.arr rows),
    ("axiom_union", toJson ((graph.axioms.qsort Name.lt).map Name.toString)), ("full_graph_nodes", toJson graph.names.size),
    ("full_graph_edges", toJson graph.edgeCount), ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("scope", toJson "Every declaration owned by NativeGeometryCore or NativeQuadranceCore, including generated declarations, is freshly checked with builtin/memo agreement. A passed status requires every axiom set to be empty. The complex geometric interpretation is outside this core audit.")])
  IO.FS.writeFile (directory / "imported-modules.json") (toJson imported).pretty
  let mut graphRows : Array Json := #[]
  for name in graph.names do
    graphRows := graphRows.push <| Json.mkObj [("name", toJson name.toString),
      ("dependencies", toJson ((direct env name).dependencies.map Name.toString))]
  IO.FS.writeFile (directory / "full-axiom-graph.json") (Json.arr graphRows).pretty
  unless bad.isEmpty do throwError "Nonempty axiom sets for {bad.size} core owners: {bad}"
  logInfo m!"Every {owned.size} core owner has builtin=memo=[]; no Mathlib/Concise module imports"
