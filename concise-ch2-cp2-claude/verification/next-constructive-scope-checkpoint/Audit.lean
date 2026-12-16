import Lean
import ScopeLegacyBridge
import Concise.ConstructiveCodeChecker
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
end ConciseAuditMemo

open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if #[`ScopeCore, `ScopeLegacyBridge].contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  let graph := buildGraph env names
  let memo := collectAll graph
  let forbiddenAll : Array Name := #[`Drk.Logicality.NativeArithmetic.traceSupported_complete,
    `Drk.Logicality.NativeArithmetic.traceSupported_derivation,
    `Drk.Logicality.NativeArithmetic.number_boundedAt,
    `Drk.Logicality.NativeArithmetic.inferTraceProof,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode,
    `Drk.Logicality.NativeArithmetic.decodeNFormula, `sorryAx]
  let forbiddenCore : Array Name := #[`Drk.Logicality.NativeArithmetic.termRegisters,
    `Drk.Logicality.NativeArithmetic.formulaRegisters,
    `Drk.Logicality.NativeArithmetic.traceSupported,
    `Drk.Logicality.NativeArithmetic.TraceSupported,
    `Drk.Logicality.NativeArithmetic.numberFormula,
    `Drk.Logicality.NativeArithmetic.NativeFormula,
    `Classical.choice, `propext, `Quot.sound]
  let standard := #[`propext, `Quot.sound, `Classical.choice]
  let mut rows : Array Json := #[]
  let mut failed : Array String := #[]
  for n in names do
    let some idx := env.getModuleIdxFor? n | throwError "Missing ownership {n}"
    let owner := env.header.moduleNames[idx]!
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes == sorted memo n do throwError "Memo mismatch {n}"
    if !axes.all standard.contains then failed := failed.push s!"Nonstandard axioms {n}"
    if owner == `ScopeCore && !axes.isEmpty then failed := failed.push s!"Core axioms {n}"
    let bans := if owner == `ScopeCore then forbiddenAll ++ forbiddenCore else forbiddenAll
    let mut found : Array Json := #[]
    for ban in bans do
      unless (env.find? ban).isSome do throwError "Unknown banned name {ban}"
      let path := pathTo graph n ban
      if !path.isEmpty then
        failed := failed.push s!"Forbidden route {n} → {ban}"
        found := found.push <| Json.mkObj [("target",toJson ban.toString),("path",toJson (path.map Name.toString))]
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("module",toJson owner.toString),
      ("kind",toJson (direct env n).kind),("axioms",toJson (axes.map Name.toString)),
      ("forbidden_hits",toJson found)]
  let routes : Array (Name × Array Name) := #[
    (`Concise.ConstructiveScopeDraft.term_mem_legacy, #[`Concise.ConstructiveScopeDraft.termRegisters,`Drk.Logicality.NativeArithmetic.termRegisters]),
    (`Concise.ConstructiveScopeDraft.formula_mem_legacy, #[`Concise.ConstructiveScopeDraft.formulaRegisters,`Drk.Logicality.NativeArithmetic.formulaRegisters,`Concise.ConstructiveScopeDraft.mem_removeRegister]),
    (`Concise.ConstructiveScopeDraft.termClosed_legacy, #[`Concise.ConstructiveScopeDraft.termClosed,`Concise.ConstructiveScopeDraft.term_mem_legacy]),
    (`Concise.ConstructiveScopeDraft.formulaClosed_legacy, #[`Concise.ConstructiveScopeDraft.formulaClosed,`Concise.ConstructiveScopeDraft.formula_mem_legacy]),
    (`Concise.ConstructiveScopeDraft.traceSupported_legacy, #[`Concise.ConstructiveScopeDraft.traceSupported,`Drk.Logicality.NativeArithmetic.traceSupported,`Concise.ConstructiveScopeDraft.member_term_legacy]),
    (`Concise.ConstructiveScopeDraft.recognized_legacy, #[`Concise.ConstructiveScopeDraft.traceSupported_legacy,`Drk.Logicality.NativeArithmetic.traceSupported_iff])]
  let mut routeRows : Array Json := #[]
  for (root,required) in routes do
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo graph root target
      if path.isEmpty then failed := failed.push s!"Missing route {root} → {target}"
      paths := paths.push <| Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))]
    routeRows := routeRows.push <| Json.mkObj [("root",toJson root.toString),("required",toJson paths)]
  liftIO <| IO.FS.writeFile "/private/tmp/CH2ConstructiveScopeDraft/owned-axioms.json" (Json.pretty (toJson rows))
  liftIO <| IO.FS.writeFile "/private/tmp/CH2ConstructiveScopeDraft/routes.json" (Json.pretty (toJson routeRows))
  liftIO <| IO.FS.writeFile "/private/tmp/CH2ConstructiveScopeDraft/audit-summary.json" (Json.pretty <| Json.mkObj [
    ("status",toJson (if failed.isEmpty then "passed" else "failed")),("owned_count",toJson names.size),
    ("graph_nodes",toJson graph.names.size),("graph_edges",toJson graph.edgeCount),
    ("builtin_memo_all_owned_equal",toJson true),("failures",toJson failed)])
  logInfo m!"Owned {names.size}; route roots {routes.size}; failures {failed}"
  unless failed.isEmpty do throwError "Full scope audit failed"
