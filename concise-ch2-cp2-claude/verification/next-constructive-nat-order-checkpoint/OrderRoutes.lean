import Lean
import Concise.ConstructiveScopeCompleteness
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
  let root := `Concise.ConstructiveScope.complete
  let excluded := `Drk.Logicality.NativeArithmetic.number_boundedAt
  let graph := buildGraph env #[root]
  let info := (env.find? `Concise.ConstructiveScope.derivation).get!
  let helpers := (info.value?.get!).getUsedConstants.filter (fun n => n.toString.endsWith "constructiveNatTransOrd" || n.toString.endsWith "constructiveNatLawfulBCmp")
  unless helpers.size == 2 do throwError "Missing actual comparison supplier: {helpers}"
  let mut helperRows : Array Json := #[]
  for name in helpers do
    let axes := (← collectAxioms name).qsort Name.lt
    unless axes.all (fun ax => ax == `propext || ax == `Quot.sound) do throwError "Unexpected supplier axioms {name}: {axes}"
    helperRows := helperRows.push <| Json.mkObj [("name",toJson name.toString),("axioms",toJson (axes.map Name.toString)),
      ("path_from_complete",toJson ((pathTo graph root name).map Name.toString)),
      ("quotient_path",toJson ((pathTo graph name `Quot.sound).map Name.toString))]
  let mut forbiddenRows : Array Json := #[]
  for bad in #[`Nat.instTransOrd, `instLawfulBCmpCompare_mathlib, `Classical.choice] do
    let path := pathAvoiding graph root bad excluded
    unless path.isEmpty do throwError "Incidental comparison dependency {path}"
    forbiddenRows := forbiddenRows.push <| Json.mkObj [("target",toJson bad.toString),("path_avoiding_bounded_provider",toJson (path.map Name.toString))]
  let axioms := (← collectAxioms root).qsort Name.lt
  unless axioms == (#[`propext, `Quot.sound, `Classical.choice]).qsort Name.lt do throwError "Unexpected endpoint axioms {axioms}"
  let semantic := pathTo graph root `Classical.choice
  unless semantic.contains excluded && semantic.contains `Classical.not_not do throwError "Missing documented semantic DNE path"
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-nat-order/order-routes.json" <| Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("excluded_semantic_provider",toJson excluded.toString),
    ("full_axioms",toJson (axioms.map Name.toString)),("actual_supplier_routes",toJson helperRows),
    ("forbidden_incidental_routes",toJson forbiddenRows),
    ("retained_semantic_choice_path",toJson (semantic.map Name.toString))]
  logInfo m!"Both constructive suppliers occur in the proof. No Choice route avoids bounded semantics."
