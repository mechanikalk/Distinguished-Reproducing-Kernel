import NativeUniquePairCodecs
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeUniquePairCodecsAudit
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



end NativeUniquePairCodecsAudit

open Lean Elab Command NativeUniquePairCodecsAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected Lean version"
  let env ← getEnv
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-datum-clauses/codecs"
  let mut owned : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `NativeUniquePairCodecs then owned := owned.push name
  owned := owned.qsort Name.lt
  unless !owned.isEmpty do throwError "Empty codec inventory"
  let graph := buildGraph env owned
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  for name in owned do
    let builtin := (← collectAxioms name).qsort Name.lt
    let cached := sorted memo name
    unless builtin == cached && builtin.isEmpty do
      throwError "Core axiom dependency {name}: builtin={builtin}, memo={cached}"
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson "NativeUniquePairCodecs"), ("kind", toJson (direct env name).kind),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
  let graphRows := graph.names.map fun name => Json.mkObj [
    ("name", toJson name.toString), ("kind",toJson (direct env name).kind),
    ("references", toJson ((direct env name).dependencies.map Name.toString))]
  IO.FS.writeFile (directory / "full-imported-graph.json") (Json.pretty (Json.arr graphRows))
  let root := `Concise.NativeUniquePairCodecs.checkCode
  let route := buildGraph env #[root]
  let required := #[`Concise.NativeUniquePairCodecs.decodeProblem,
    `Concise.NativeUniquePairCodecs.decodeCertificate, `Concise.NativeUniquePairCore.check,
    `Concise.NativeUniquePairCore.checkExistence, `Concise.NativeIdealCore.check,
    `Concise.NativeGeometryCore.checkEq, `Concise.NativeGeometryCore.normalize]
  for name in required do
    unless route.nodes.contains name do throwError "Missing generic checker supplier {name}"
  for name in route.names do
    if name.toString.startsWith "Concise.NativeCompanion" ||
        name.toString.startsWith "Concise.NativeQuadrance" then
      throwError "Unexpected target supplier {name}"
  IO.FS.writeFile (directory / "checkCode-route.json") (Json.pretty <| Json.mkObj [
    ("root",toJson root.toString), ("node_count",toJson route.names.size),
    ("required",toJson (required.map Name.toString)),
    ("closure",toJson (route.names.map Name.toString)), ("target_suppliers_absent",toJson true)])
  let imported := env.header.moduleNames.map Name.toString
  let allowed := #["Concise.NativeGeometryCore", "Concise.NativeGeometryCodecs",
    "NativeIdealCore", "NativeUniquePairCore", "NativeUniquePairCodecs"]
  unless imported.all (fun name => name == "Init" || name.startsWith "Init." ||
      name == "Lean" || name.startsWith "Lean." || name == "Std" || name.startsWith "Std." ||
      allowed.contains name) do
    throwError "Unexpected mathematical imports: {imported}"
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status", toJson "passed"), ("owned_count", toJson owned.size), ("rows", Json.arr rows),
    ("axiom_union", toJson (graph.axioms.map Name.toString)), ("full_graph_nodes", toJson graph.names.size),
    ("full_graph_edges", toJson graph.edgeCount), ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("scope", toJson "Every owner of the Init-only NativeUniquePairCodecs module, including generated declarations, is checked with builtin collectAxioms and independent memoized complete TYPE/BODY closure. Both sets are empty. Lean/Std are auditor imports, not proof-module dependencies. Complex interpretation and target companion claims are outside this audit.")])
  IO.FS.writeFile (directory / "imported-modules.json") (toJson imported).pretty
  logInfo m!"Every {owned.size} codec owner has builtin=memo=[]; exact import boundary passed"
