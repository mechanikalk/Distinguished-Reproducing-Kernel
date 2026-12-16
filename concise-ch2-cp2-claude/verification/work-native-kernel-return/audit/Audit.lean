import NativeEqualityCore
import NativeEqualitySemantics
import NativeEqualityProblemCore
import NativeEqualityProblemSemantics
import NativeKernelReturnCore
import NativeKernelReturnMeaning
import NativeKernelReturnProblemCore
import NativeKernelReturnProblemMeaning
import NativeFrameKernelCore
import NativeFrameKernelMeaning
import NativeEqualityCodecs
import NativeEqualityProblemInterpretation
import NativeEqualityProblemMembership
import NativeKernelReturnMembership
import NativeFrameKernelMembership
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeKernelCohortAudit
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



end NativeKernelCohortAudit
open Lean Elab Command NativeKernelCohortAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected Lean version"
  let env ← getEnv
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-kernel-return/audit"
  let modules : Array Name := #[`NativeEqualityCore, `NativeEqualitySemantics, `NativeEqualityProblemCore, `NativeEqualityProblemSemantics, `NativeKernelReturnCore, `NativeKernelReturnMeaning, `NativeKernelReturnProblemCore, `NativeKernelReturnProblemMeaning, `NativeFrameKernelCore, `NativeFrameKernelMeaning, `NativeEqualityCodecs, `NativeEqualityProblemInterpretation, `NativeEqualityProblemMembership, `NativeKernelReturnMembership, `NativeFrameKernelMembership]
  let coreModules : Array Name := #[`NativeEqualityCore, `NativeEqualityProblemCore, `NativeKernelReturnCore, `NativeKernelReturnProblemCore, `NativeFrameKernelCore, `NativeEqualityCodecs]
  let historicalModules : Array Name := #[`Drk.Papers.NoFreeParameters.CarriedAnchorFrame,
    `Drk.Papers.NoFreeParameters.CommutatorSelection,
    `Drk.Papers.NoFreeParameters.KernelJetCarrier,
    `Drk.Papers.NoFreeParameters.KernelJetGenerator,
    `Drk.Papers.NoFreeParameters.KernelSectionTransport,
    `Drk.Papers.NoFreeParameters.GlobalReturnSuccessor,
    `Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor,
    `Drk.Papers.NoFreeParameters.ActualGeneratedCarrier,
    `Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion,
    `Drk.Papers.NoFreeParameters.CompactCubicSections]
  let mut owned : Array Name := #[]
  let mut inventory : Array Json := #[]
  let mut suppliers : Array Json := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx]!
    if modules.contains module then owned := owned.push name
    if historicalModules.contains module && (direct env name).kind == "theorem" then
      suppliers := suppliers.push <| Json.mkObj [("name", toJson name.toString),
        ("module", toJson module.toString), ("kind", toJson "theorem")]
  owned := owned.qsort Name.lt
  unless !owned.isEmpty do throwError "Empty native kernel inventory"
  for name in owned do
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    inventory := inventory.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString), ("kind", toJson (direct env name).kind)]
  IO.FS.writeFile (directory / "compiled-inventory.json") (Json.arr inventory).pretty
  IO.FS.writeFile (directory / "historical-supplier-inventory.json") (Json.arr suppliers).pretty
  IO.FS.writeFile (directory / "imported-modules.json") (toJson (env.header.moduleNames.map Name.toString)).pretty
  let graph := buildGraph env owned
  let mut graphRows : Array Json := #[]
  for name in graph.names do
    let node := direct env name
    unless node.kind != "missing" do throwError "Missing graph constant {name}"
    let info := env.checked.get.find? name
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson ((((env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)),
      ("kind", toJson node.kind), ("dependencies", toJson (node.dependencies.map Name.toString)),
      ("type_references", toJson (typeRefs.map Name.toString)),
      ("body_references", toJson (bodyRefs.map Name.toString))]
  IO.FS.writeFile (directory / "full-graph.json") (Json.arr graphRows).pretty
  logInfo m!"Exported {owned.size} owners and {graph.names.size} full dependency nodes"
  let memo := collectAll graph
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut rows : Array Json := #[]
  for name in owned do
    let builtin := (← collectAxioms name).qsort Name.lt
    let cached := sorted memo name
    unless builtin == cached do throwError "Builtin/memo mismatch {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    let module := env.header.moduleNames[idx]!
    unless builtin.all allowed.contains && (!coreModules.contains module || builtin.isEmpty) do
      throwError "Axiom policy failure {name}: {builtin}"
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson module.toString), ("kind", toJson (direct env name).kind),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status", toJson "passed"), ("owned_count", toJson owned.size), ("rows", Json.arr rows),
    ("axiom_union", toJson ((graph.axioms.qsort Name.lt).map Name.toString)),
    ("core_modules", toJson (coreModules.map Name.toString)),
    ("full_graph_nodes", toJson graph.names.size), ("full_graph_edges", toJson graph.edgeCount)])
  logInfo m!"Kernel cohort audit passed: {owned.size} owned builtin/memo queries"
