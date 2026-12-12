import NativeJointExternalAssembly
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeJointSemanticAudit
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


end NativeJointSemanticAudit

open Lean Elab Command NativeJointSemanticAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/semantic-audit-v2"
  let env ← getEnv
  IO.FS.writeFile (directory / "imported-modules.json") (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if #[`NativeSectionRows, `NativeJointSourceModel, `NativeJointRelationModel, `NativeJointExternalAssembly].contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  IO.FS.writeFile (directory / "compiled-inventory.json") (Json.pretty <| toJson (names.map Name.toString))
  unless names.size > 0 do throwError "Empty membership ownership inventory"
  let historicalModules : Array Name := #[`Drk.Papers.NoFreeParameters.ActualGeneratedCarrier, `Drk.Papers.NoFreeParameters.CarriedAnchorFrame, `Drk.Papers.NoFreeParameters.CommutatorSelection, `Drk.Papers.NoFreeParameters.CompactCubicSections, `Drk.Papers.NoFreeParameters.GeneratedSectionPresentations, `Drk.Papers.NoFreeParameters.GlobalReturnSuccessor, `Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion, `Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor, `Drk.Papers.NoFreeParameters.KernelJetCarrier, `Drk.Papers.NoFreeParameters.KernelJetGenerator, `Drk.Papers.NoFreeParameters.KernelSectionTransport, `Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry]
  let historicalNames := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if historicalModules.contains env.header.moduleNames[idx]! && (direct env n).kind == "theorem" then some n else none).toArray.qsort Name.lt
  IO.FS.writeFile (directory / "historical-supplier-inventory.json") (Json.arr <| historicalNames.map fun n =>
    Json.mkObj [("name",toJson n.toString),("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString))]).pretty
  let mut expressions : Array Json := #[]
  for n in names do
    let info := env.checked.get.find? n
    let typeExpr := (info.map fun i => reprStr i.type).getD "MISSING"
    let bodyExpr := ((info.bind fun i => i.value? (allowOpaque := true)).map reprStr).getD "NO_BODY"
    expressions := expressions.push <| Json.mkObj [("name",toJson n.toString),("type_expr",toJson typeExpr),("body_expr",toJson bodyExpr),
      ("universe_parameters",toJson (((info.map fun i => i.levelParams).getD []).map Name.toString))]
  IO.FS.writeFile (directory / "owned-expressions.json") (Json.arr expressions).pretty
  let supplements : Array Name := #[]
  let graph := buildGraph env (names ++ supplements)
  let memo := collectAll graph
  let mut graphRows : Array Json := #[]
  for n in graph.names do
    let node := (graph.nodes.find? n).getD ⟨#[],false,"missing"⟩
    let info := env.checked.get.find? n
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson node.kind),
      ("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)),
      ("dependencies",toJson (node.dependencies.map Name.toString)),
      ("type_references",toJson (typeRefs.map Name.toString)),
      ("body_references",toJson (bodyRefs.map Name.toString))]
  IO.FS.writeFile (directory / "full-graph.json") (Json.arr graphRows).pretty
  let mut rows : Array Json := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    let cached := sorted memo n
    unless axes == cached do throwError "Builtin/memo mismatch {n}"
    unless axes.all (fun a => #[`propext, `Quot.sound, `Classical.choice].contains a) do
      throwError "Unexpected axiom {n}: {axes}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),
      ("kind",toJson (direct env n).kind),("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)),("builtin_axioms",toJson (axes.map Name.toString)),
      ("memoized_axioms",toJson (cached.map Name.toString)),("equal",toJson true)]
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson names.size),("rows",Json.arr rows),
    ("graph_nodes",toJson graph.names.size),("graph_edges",toJson graph.edgeCount)])
  logInfo m!"Audited {names.size} ordinary joint semantic owners and exported {graph.names.size} full imported graph nodes"
