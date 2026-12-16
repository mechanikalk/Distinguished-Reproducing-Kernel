import Lean
import Concise

/-!
Experimental multi-root memoization of Lean 4.29.1's CollectAxioms collector.
This does not replace the official audit. Outputs are confined to /private/tmp.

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

namespace CH2MemoAxioms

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
  ``Lean.Expr.foldConsts, Name.mkSimple "CH2MemoAxioms_intentionally_missing"]

end CH2MemoAxioms

open Lean Elab Command CH2MemoAxioms in
run_cmd do
  let env ← getEnv
  let mut owned : Array (Name × Name) := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[idx]!
    if ownedModule moduleName then owned := owned.push (name, moduleName)
  let mut samples := sampleNames
  for (name, _) in owned do
    if name.toString.startsWith "_private." then
      samples := samples.push name
      break
  let graphStart ← IO.monoMsNow
  let graph := buildGraph env ((owned.map Prod.fst) ++ samples)
  let graphEnd ← IO.monoMsNow
  let results := collectAll graph
  let collectEnd ← IO.monoMsNow
  let mut comparisons : Array Json := #[]
  for name in samples do
    let builtin := (← collectAxioms name).qsort Name.lt
    let memoized := sorted results name
    unless builtin == memoized do
      throwError "Memoized axiom mismatch at {name}: built-in {builtin}, memoized {memoized}"
    comparisons := comparisons.push (Json.mkObj [
      ("name", toJson name.toString), ("equal", toJson true),
      ("axioms", toJson (memoized.map Name.toString))])
  let compareEnd ← IO.monoMsNow
  let mut rows : Array Json := #[]
  for (name, moduleName) in owned do
    let some node := graph.nodes.find? name | throwError "Missing graph root {name}"
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson moduleName.toString),
      ("kind", toJson node.kind), ("axioms", toJson ((sorted results name).map Name.toString))])
  let report := Json.mkObj [
    ("status", toJson "experimental-sample-equivalent"),
    ("policy", toJson "Exact Lean 4.29.1 checked-kernel collectAxioms edges; memoized reverse reachability; axiom sets sorted by Name.lt"),
    ("owned_count", toJson owned.size),
    ("graph_node_count", toJson graph.names.size),
    ("graph_edge_count", toJson graph.edgeCount),
    ("graph_axioms", toJson ((graph.axioms.qsort Name.lt).map Name.toString)),
    ("graph_build_ms", toJson (graphEnd - graphStart)),
    ("memoized_collect_ms", toJson (collectEnd - graphEnd)),
    ("builtin_comparison_ms", toJson (compareEnd - collectEnd)),
    ("sample_comparisons", toJson comparisons),
    ("declarations", toJson rows)]
  IO.FS.writeFile "/private/tmp/CH2MemoAxioms-report.json" report.pretty
  logInfo m!"Memoized {owned.size} module-owned declarations through {graph.names.size} nodes / {graph.edgeCount} edges; compared {samples.size} built-in samples. Graph {graphEnd - graphStart}ms; closures {collectEnd - graphEnd}ms; samples {compareEnd - collectEnd}ms."
