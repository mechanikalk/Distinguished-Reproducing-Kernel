import Lean
import Concise.ConstructiveScopeBridge
import Concise.ConstructiveScopeCompleteness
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
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `Concise.ConstructiveScopeCompleteness then some n else none).toArray.qsort Name.lt
  let some oldInfo := env.find? `Concise.ConstructiveCompleteness.traceSupported_complete | throwError "Missing old endpoint"
  let some newInfo := env.find? `Concise.ConstructiveScope.complete | throwError "Missing new endpoint"
  let graph := buildGraph env (names ++ oldInfo.type.getUsedConstants ++ newInfo.type.getUsedConstants)
  let memo := collectAll graph
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.termRegisters,
    `Drk.Logicality.NativeArithmetic.formulaRegisters,
    `Drk.Logicality.NativeArithmetic.TraceSupported, `Drk.Logicality.NativeArithmetic.traceSupported,
    `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Drk.Logicality.NativeArithmetic.traceSupported_derivation,
    `Concise.ConstructiveCompleteness.traceSupported_complete, `Concise.ConstructiveCompleteness.traceSupported_derivation,
    `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceProofCode,
    `Drk.Logicality.NativeArithmetic.decodeNFormula, `sorryAx]
  for n in forbidden do
    unless (env.find? n).isSome do throwError "Unknown forbidden {n}"
  let standard := #[`propext, `Quot.sound, `Classical.choice]
  let mut rows : Array Json := #[]
  let mut failures : Array String := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes == sorted memo n do throwError "Memo mismatch {n}"
    if !axes.all standard.contains then failures := failures.push s!"Nonstandard axiom {n}"
    if axes.contains `Classical.choice && n != `Concise.ConstructiveScope.complete && n != `Concise.ConstructiveScope.derivation then
      failures := failures.push s!"Incidental Choice in owned helper {n}"
    let mut pending := #[n]
    let mut seen : NameHashSet := {}
    let mut cursor := 0
    let mut hits : Array String := #[]
    while cursor < pending.size do
      let d := pending[cursor]!
      cursor := cursor + 1
      if seen.contains d then continue
      seen := seen.insert d
      let text := d.toString
      let inLegacyBridge := match env.getModuleIdxFor? d with
        | some idx => env.header.moduleNames[idx]! == `Concise.ConstructiveScopeBridge
        | none => false
      if forbidden.contains d || text == "Finset" || text.startsWith "Finset." || (text.splitOn ".Finset.").length > 1 || inLegacyBridge then
        hits := hits.push text
      pending := pending ++ (direct env d).dependencies
    if !hits.isEmpty then failures := failures.push s!"Forbidden scope route {n}: {hits}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
      ("axioms",toJson (axes.map Name.toString)),("dependency_count",toJson seen.size),
      ("forbidden_hits",toJson hits)]
  let typeAxes := fun (info : ConstantInfo) => Id.run do
    let mut axes : Array Name := #[]
    for dep in info.type.getUsedConstants do
      for ax in sorted memo dep do
        if !axes.contains ax then axes := axes.push ax
    return axes.qsort Name.lt
  let avoiding := pathAvoiding graph `Concise.ConstructiveScope.complete `Classical.choice `Drk.Logicality.NativeArithmetic.number_boundedAt
  if !avoiding.isEmpty then failures := failures.push s!"Incidental Choice outside bounded semantics: {avoiding}"
  for bad in #[`Nat.instTransOrd, `instLawfulBCmpCompare_mathlib] do
    let path := pathAvoiding graph `Concise.ConstructiveScope.complete bad `Drk.Logicality.NativeArithmetic.number_boundedAt
    if !path.isEmpty then failures := failures.push s!"Incidental order supplier: {path}"
  let oldAxes := typeAxes oldInfo
  let newAxes := typeAxes newInfo
  if !newAxes.isEmpty then failures := failures.push s!"New endpoint type not empty: {newAxes}"
  let mut typePaths : Array Json := #[]
  for ax in oldAxes do
    let mut shortest : Array Name := #[]
    for dep in oldInfo.type.getUsedConstants do
      let path := pathTo graph dep ax
      if !path.isEmpty && (shortest.isEmpty || path.size < shortest.size) then shortest := path
    typePaths := typePaths.push <| Json.mkObj [("axiom",toJson ax.toString),("type_origin_path",toJson (shortest.map Name.toString))]
  let req : Array Name := #[`Concise.ConstructiveScope.supported_of_check,
    `Concise.ConstructiveScope.supported_substitute,`Concise.ConstructiveScope.formulaRegisters_substitute,
    `Concise.ConstructiveScope.closedValue_of_registers_nil,
    `Concise.ConstructiveScope.children_from_derivations,
    `Concise.ConstructiveTraceChecker.infer,`Concise.ConstructiveSoundness.formula_substitution,
    `Drk.Logicality.NativeArithmetic.number_boundedAt]
  let mut routes : Array Json := #[]
  for target in req do
    let path := pathTo graph `Concise.ConstructiveScope.complete target
    if path.isEmpty then failures := failures.push s!"Missing complete path {target}"
    routes := routes.push <| Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))]
  let mut semantics : Array Json := #[]
  for ax in standard do
    semantics := semantics.push <| Json.mkObj [("axiom",toJson ax.toString),
      ("full_endpoint_path",toJson ((pathTo graph `Concise.ConstructiveScope.complete ax).map Name.toString)),
      ("bounded_provider_path",toJson ((pathTo graph `Drk.Logicality.NativeArithmetic.number_boundedAt ax).map Name.toString))]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-nat-order/reverse-import/owned-axioms.json" (Json.pretty (toJson rows))
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-nat-order/reverse-import/routes.json" (Json.pretty (toJson routes))
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-nat-order/reverse-import/type-boundary.json" (Json.pretty <| Json.mkObj [
    ("old_endpoint_type_axioms",toJson (oldAxes.map Name.toString)),("new_endpoint_type_axioms",toJson (newAxes.map Name.toString)),
    ("old_type_paths",toJson typePaths),("retained_semantics",toJson semantics),
    ("choice_path_avoiding_bounded_provider",toJson ((pathAvoiding graph `Concise.ConstructiveScope.complete `Classical.choice `Drk.Logicality.NativeArithmetic.number_boundedAt).map Name.toString)),
    ("supported_of_check_axioms",toJson ((sorted memo `Concise.ConstructiveScope.supported_of_check).map Name.toString))])
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-nat-order/reverse-import/audit-summary.json" (Json.pretty <| Json.mkObj [
    ("status",toJson (if failures.isEmpty then "passed" else "failed")),("owned_count",toJson names.size),
    ("all_builtin_memo_equal",toJson true),("mixed_legacy_bridge_import",toJson true),("failures",toJson failures)])
  logInfo m!"Owned {names.size}; failure count {failures.size}"
  unless failures.isEmpty do throwError "Direct constructive-scope completeness audit failed"
