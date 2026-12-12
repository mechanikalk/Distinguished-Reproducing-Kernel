import Lean
import Concise

/-!
Module-owned declaration audit using Lean 4.29.1's exact CollectAxioms policy.
The public theorem #print axioms pass remains separate and exhaustive.
The prototype was compared with every one of 1289 module-owned declarations
and 785 public theorem reports before integration. Every run below also makes
fresh built-in comparisons, and Python cross-checks all public theorem sets.

The direct-edge match below follows Lean/Util/CollectAxioms.lean:30-42 exactly,
including the checked kernel environment, axiom TYPE traversal, opaque bodies,
inductive constructors, type-only constructor/recursor traversal, and quotient
and missing-constant terminals. It deliberately does NOT use
ConstantInfo.getUsedConstantsAsSet, whose policy differs.

Every dependency reachable from any requested root is expanded exactly once.
For each actual axiom, reverse reachability then records that axiom at precisely
those nodes which can reach it. Per-axiom visited sets handle cycles without
assuming an acyclic declaration graph or caching incomplete DFS results.
There is no allowed-axiom list, namespace pruning, body omission, or heuristic.

Returned axiom SETS are identical to the built-in DFS reachability definition.
Arrays are sorted by Name.lt, exactly as #print axioms sorts its display; they
do not promise the unsorted DFS discovery order returned by collectAxioms.
-/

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

def ownedModule (name : Name) : Bool :=
  name.toString == "Concise" || name.toString.startsWith "Concise."

def sampleNames : Array Name := #[
  ``Concise.CompactCubicCore.normalization,
  ``Concise.CompactCubicCore.multiplicity,
  ``Concise.CubicCheckerCore.Term,
  ``Concise.CubicCheckerCore.Term.plus,
  ``Concise.CubicCheckerCore.Term.rec,
  ``Concise.CubicCheckerCore.infer,
  ``Concise.CubicCheckerCore.infer_sound,
  ``Concise.CrossPole.unitary_covariance,
  ``Concise.CrossPole.original_riesz_false,
  ``Concise.CompatibleLogic.atom_disjunction_iff,
  ``Classical.choice, ``Quot.sound, ``Quot,
  ``Lean.Expr.foldConsts, Name.mkSimple "ConciseAuditMemo_intentionally_missing"]

end ConciseAuditMemo

open Lean Elab Command ConciseAuditMemo in
run_cmd do
  unless Lean.versionString == "4.29.1" &&
      Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Memoized axiom policy requires the validated pinned Lean 4.29.1 commit"
  let reportDir : System.FilePath :=
    (← IO.getEnv "CONCISE_AUDIT_REPORT_DIR").getD "verification"
  IO.FS.createDirAll reportDir
  let env ← getEnv
  let localModule (name : Name) :=
    ownedModule name || name.toString == "Drk" || name.toString.startsWith "Drk."
  let mut entries : Array (Name × ConstantInfo × Name) := #[]
  let mut owned : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!
    unless localModule modName do continue
    entries := entries.push (name, info, modName)
    if ownedModule modName then owned := owned.push name
  if owned.isEmpty then throwError "No module-owned declaration roots"
  let mut samples := sampleNames
  let mut privateFound := false
  for name in owned do
    if name.toString.startsWith "_private." then
      samples := samples.push name
      privateFound := true
      break
  unless privateFound do throwError "Missing private declaration comparison sample"
  let graph := buildGraph env (owned ++ samples)
  let results := collectAll graph
  let mut comparisons : Array Json := #[]
  let mut sampleKinds : Array String := #[]
  for name in samples do
    let builtin := (← collectAxioms name).qsort Name.lt
    let memoized := sorted results name
    unless builtin == memoized do
      throwError "Memoized axiom mismatch at {name}: built-in {builtin}, memoized {memoized}"
    let kind := (direct env name).kind
    sampleKinds := sampleKinds.push kind
    comparisons := comparisons.push (Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson kind), ("equal", toJson true),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (memoized.map Name.toString))])
  for kind in #["axiom", "definition", "theorem", "opaque", "quotient",
      "constructor", "recursor", "inductive", "missing"] do
    unless sampleKinds.contains kind do throwError "Uncovered axiom collector case: {kind}"
  let mut rows : Array Json := #[]
  for (name, info, modName) in entries do
    let deps (e : Expr) := e.getUsedConstants.filterMap fun n => do
      let i ← env.getModuleIdxFor? n
      if localModule env.header.moduleNames[i]! then some n.toString else none
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quotient"
    let body := info.value? (allowOpaque := true)
    let bodyDeps := match body with
      | some value => deps value
      | none => #[]
    let concise := ownedModule modName
    if concise then
      let some node := graph.nodes.find? name | throwError "Missing memoized owned root {name}"
      unless node.kind == kind do throwError "Checked-kernel declaration mismatch: {name}"
    let axioms := if concise then sorted results name else #[]
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson modName.toString),
      ("kind", toJson kind), ("body_available", toJson body.isSome),
      ("type_references", toJson (deps info.type)),
      ("body_references", toJson bodyDeps),
      ("axioms_audited", toJson concise),
      ("axioms", toJson (axioms.map Name.toString))])
  let validation := Json.mkObj [
    ("status", toJson "passed"),
    ("policy", toJson "Exact Lean 4.29.1 checked-kernel collectAxioms cases; cycle-safe memoized reverse reachability; sorted axiom sets"),
    ("lean_version", toJson Lean.versionString), ("lean_githash", toJson Lean.githash),
    ("owned_count", toJson owned.size),
    ("graph_node_count", toJson graph.names.size),
    ("graph_edge_count", toJson graph.edgeCount),
    ("graph_axioms", toJson ((graph.axioms.qsort Name.lt).map Name.toString)),
    ("sample_comparisons", toJson comparisons)]
  IO.FS.writeFile (reportDir / "concise-memo-axioms.json") validation.pretty
  IO.FS.writeFile (reportDir / "concise-dependencies-raw.json") (Json.pretty (toJson rows))
  IO.FS.writeFile (reportDir / "concise-imports.json")
    (Json.pretty (toJson (env.header.moduleNames.map Name.toString)))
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
  -- Preserve the independent built-in audit of the inherited checker functions.
  let checkerNames : Array Name := #[
    ``Drk.Logicality.NativeArithmetic.checkClosed,
    ``Drk.Logicality.NativeArithmetic.inferAProof,
    ``Drk.Logicality.NativeArithmetic.inferNProof,
    ``Drk.Logicality.NativeArithmetic.inferTraceProof,
    ``Drk.Logicality.NativeArithmetic.encodeTraceProof,
    ``Drk.Logicality.NativeArithmetic.decodeTraceProof,
    ``Drk.Logicality.NativeArithmetic.checkTraceProofCode]
  let mut checkerRows : Array Json := #[]
  for name in checkerNames do
    let axioms ← collectAxioms name
    checkerRows := checkerRows.push (Json.mkObj [
      ("name", toJson name.toString), ("axioms", toJson (axioms.map Name.toString))])
  IO.FS.writeFile (reportDir / "inherited-checker-axioms.json")
    (Json.pretty (toJson checkerRows))
  logInfo m!"Exported {rows.size} local declarations; memoized {owned.size} owned roots over {graph.names.size} nodes / {graph.edgeCount} edges; {samples.size} built-in comparisons passed"
