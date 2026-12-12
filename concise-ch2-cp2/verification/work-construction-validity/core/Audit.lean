import Concise.ConstructionValidityCore
import Lean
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
  let modules := #[`Concise.CompactCubicCore,`Concise.PolynomialSemanticsCore,
    `Concise.CubicCheckerCore,`Concise.ProductCertificateCore,`Concise.IncidenceCertificateCore,
    `Concise.ConstructionValidityCore]
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  let graph := buildGraph env names
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  for n in names do
    let ax := (← collectAxioms n).qsort Name.lt
    unless ax == sorted memo n do throwError "Builtin/memo mismatch {n}"
    unless ax.isEmpty do throwError "Nonempty core axioms {n}: {ax}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),
      ("module",toJson env.header.moduleNames[idx]!.toString),
      ("kind",toJson (direct env n).kind),("axioms",toJson (ax.map Name.toString))]
  for n in graph.names do
    if (direct env n).kind == "missing" then throwError "Unresolved dependency {n}"
  let imports := env.header.moduleNames.map Name.toString
  if imports.any (·.startsWith "Mathlib") then throwError "Unexpected Mathlib import"
  let newNames := names.filter fun n =>
    match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx]! == `Concise.ConstructionValidityCore
    | none => false
  let coverage := `Concise.ConstructionValidityCore.formula_meaning
  let arbitrary := `Concise.ConstructionValidityCore.check_sound
  for target in #[coverage,`Concise.CubicCheckerCore.check_sound] do
    if (pathTo graph arbitrary target).isEmpty then throwError "Missing generic proof route {target}"
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/core/owned-axioms.json" <| Json.pretty <| toJson rows
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/core/audit-summary.json" <| Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("freshly_compiled_local_modules",toJson (modules.map Name.toString)),
    ("new_owned_count",toJson newNames.size),("all_six_modules_owned_count",toJson names.size),
    ("all_builtin_memo_equal",toJson true),("all_axioms_empty",toJson true),
    ("missing_graph_nodes",toJson (0:Nat)),("mathlib_imports",toJson (#[] : Array String)),
    ("imports",toJson imports)]
  logInfo m!"Empty axioms verified for all {names.size} declarations, including {newNames.size} new module owners."
