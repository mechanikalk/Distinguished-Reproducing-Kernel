import Concise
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
def validateAuditSyntax : CommandElabM Unit := do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected Lean version"
  let env ← getEnv
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-expansion-integration/canonical-audit"
  let modules : Array Name := #[`Concise.NativeAdjointKernelCore,`Concise.NativeAdjointKernelMeaning,`Concise.NativeFiniteSumCore,`Concise.NativeFiniteSumSemantics,`Concise.NativeFiniteSumCodecs,`Concise.NativeExpansionCore,`Concise.NativeExpansionMeaning,`Concise.NativeFiniteSumInterpretation,`Concise.NativeFiniteSumMembership,`Concise.NativeExpansionMembership,`Concise.NativeSpecificationAssembly]
  let coreModules : Array Name := #[`Concise.NativeAdjointKernelCore,`Concise.NativeFiniteSumCore,`Concise.NativeFiniteSumCodecs,`Concise.NativeExpansionCore]
  let historicalModules : Array Name := #[`Drk.Papers.NoFreeParameters.CarriedAnchorFrame,
    `Drk.Papers.NoFreeParameters.CommutatorSelection,
    `Drk.Papers.NoFreeParameters.KernelJetCarrier,
    `Drk.Papers.NoFreeParameters.KernelJetGenerator,
    `Drk.Papers.NoFreeParameters.KernelSectionTransport,
    `Drk.Papers.NoFreeParameters.GlobalReturnSuccessor,
    `Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor,
    `Drk.Papers.NoFreeParameters.ActualGeneratedCarrier,
    `Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion,
    `Drk.Papers.NoFreeParameters.CompactCubicSections,
    `Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry,
    `Drk.Papers.NoFreeParameters.GeneratedSectionPresentations]
  let conciseModule (m : Name) := m.toString == "Concise" || m.toString.startsWith "Concise."
  let localModule (m : Name) := conciseModule m || m.toString == "Drk" || m.toString.startsWith "Drk."
  let mut allOwned : Array Json := #[]
  let mut localRows : Array Json := #[]
  let mut namespaceTheorems := 0
  let mut ownedTheorems := 0
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    let k := (direct env n).kind
    if k == "theorem" && n.toString.startsWith "Concise." then namespaceTheorems := namespaceTheorems + 1
    if conciseModule m then
      allOwned := allOwned.push <| Json.mkObj [("name",toJson n.toString),("module",toJson m.toString),("kind",toJson k)]
      if k == "theorem" then ownedTheorems := ownedTheorems + 1
    unless localModule m do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun dep => do
      let i ← env.getModuleIdxFor? dep
      if localModule env.header.moduleNames[i]! then some dep.toString else none
    let body := info.value? (allowOpaque := true)
    let bodyDeps := match body with | some e => deps e | none => #[]
    localRows := localRows.push <| Json.mkObj [("name",toJson n.toString),("module",toJson m.toString),
      ("kind",toJson k),("body_available",toJson body.isSome),("type_references",toJson (deps info.type)),("body_references",toJson bodyDeps)]
  IO.FS.writeFile (directory / "all-owned-inventory.json") (Json.arr allOwned).pretty
  IO.FS.writeFile (directory / "local-references-raw.json") (Json.arr localRows).pretty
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
  let readInventory (path : System.FilePath) : CommandElabM (Array (String × String × String)) := do
    let .ok j := Json.parse (← IO.FS.readFile path) | throwError "Bad inventory JSON"
    let .ok a := j.getArr? | throwError "Bad inventory array"
    a.mapM fun row => do
      let .ok n := row.getObjValAs? String "name" | throwError "Bad name"
      let .ok m := row.getObjValAs? String "module" | throwError "Bad module"
      let .ok k := row.getObjValAs? String "kind" | throwError "Bad kind"
      return (n,m,k)
  let expected ← readInventory (directory / "expected-inventory.json")
  let baseline ← readInventory (directory / "baseline-owned-inventory.json")
  unless expected.size == 193 && baseline.size == 5926 do throwError "Wrong bound inventory"
  let mut shared : Array Name := #[]
  let mut sharedInventory : Array Json := #[]
  for (textName, expectedOwner, expectedKind) in expected do
    let some (name, _) := env.constants.toList.find? (fun (n,_) => n.toString == textName) | throwError "Missing prototype name {textName}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing actual owner {name}"
    let actualOwner := env.header.moduleNames[idx]!.toString
    unless (direct env name).kind == expectedKind do throwError "Kind changed {name}"
    if actualOwner != expectedOwner then
      unless baseline.any (fun (n,m,k) => n == textName && m == actualOwner && k == expectedKind) do
        throwError "Unclassified ownership change {name}"
      shared := shared.push name
      sharedInventory := sharedInventory.push <| Json.mkObj [("name",toJson textName),("module",toJson actualOwner),("kind",toJson expectedKind),("prototype_canonical_owner",toJson expectedOwner)]
    else
      unless owned.contains name do throwError "Expected new owner absent {name}"
  unless owned.size + shared.size == expected.size && owned.all (fun n => expected.any (fun (x,_,_) => x == n.toString)) do
    throwError "Unexpected new ownership census {owned.size} plus {shared.size} shared"
  let conciseModules := env.header.moduleNames.filter conciseModule
  unless conciseModules.size == 166 do throwError "Wrong module census"
  IO.FS.writeFile (directory / "shared-prototype-inventory.json") (Json.arr sharedInventory).pretty
  IO.FS.writeFile (directory / "census.json") (Json.pretty <| Json.mkObj [
    ("concise_modules",toJson conciseModules.size),("owned_declarations",toJson allOwned.size),
    ("owned_theorems",toJson ownedTheorems),("namespace_theorems",toJson namespaceTheorems),
    ("local_graph_rows",toJson localRows.size),("new_owned_declarations",toJson owned.size),
    ("shared_prototype_declarations",toJson shared.size),("fresh_axiom_queries_planned",toJson (owned.size+shared.size)),
    ("full_main_axiom_audit_claimed",toJson false)])
  let queried := owned ++ shared
  let graph := buildGraph env queried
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
  let mut sharedRows : Array Json := #[]
  for name in queried do
    let builtin := (← collectAxioms name).qsort Name.lt
    let cached := sorted memo name
    unless builtin == cached do throwError "Builtin/memo mismatch {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    let module := env.header.moduleNames[idx]!
    unless builtin.all allowed.contains && (!coreModules.contains module || builtin.isEmpty) do
      throwError "Axiom policy failure {name}: {builtin}"
    let row := Json.mkObj [("name", toJson name.toString),
      ("module", toJson module.toString), ("kind", toJson (direct env name).kind),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
    if modules.contains module then rows := rows.push row else sharedRows := sharedRows.push row
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr (rows ++ sharedRows)).pretty
  IO.FS.writeFile (directory / "shared-owned-axioms.json") (Json.pretty <| Json.mkObj [("status",toJson "passed"),("owned_count",toJson sharedRows.size),("rows",Json.arr sharedRows)])
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status", toJson "passed"), ("owned_count", toJson owned.size), ("rows", Json.arr rows),
    ("axiom_union", toJson ((graph.axioms.qsort Name.lt).map Name.toString)),
    ("core_modules", toJson (coreModules.map Name.toString)),
    ("full_graph_nodes", toJson graph.names.size), ("full_graph_edges", toJson graph.edgeCount)])
  logInfo m!"Finite expansion plus auxiliary assembly audit passed: {owned.size} owned builtin/memo queries"
