import Lean
import Concise.ConstructionValiditySemantics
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
  let moduleName := `Concise.ConstructionValiditySemantics
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == moduleName then some n else none).toArray.qsort Name.lt
  let publicNames : Array Name := #[`Concise.ConstructionValiditySemantics.unit_value_ne_zero,`Concise.ConstructionValiditySemantics.coordinate_zero_of_vector_zero,`Concise.ConstructionValiditySemantics.node_nonzero_of_formula,`Concise.ConstructionValiditySemantics.valid_of_all_nodes,`Concise.ConstructionValiditySemantics.valid_of_formula,`Concise.ConstructionValiditySemantics.valid_of_accepted,`Concise.ConstructionValiditySemantics.addition_of_formula,`Concise.ConstructionValiditySemantics.negation_of_formula,`Concise.ConstructionValiditySemantics.subtraction_of_formula,`Concise.ConstructionValiditySemantics.multiplication_of_formula,`Concise.ConstructionValiditySemantics.addition_of_accepted,`Concise.ConstructionValiditySemantics.negation_of_accepted,`Concise.ConstructionValiditySemantics.subtraction_of_accepted,`Concise.ConstructionValiditySemantics.multiplication_of_accepted,`Concise.ConstructionValiditySemantics.addition_certified,`Concise.ConstructionValiditySemantics.negation_certified,`Concise.ConstructionValiditySemantics.subtraction_certified,`Concise.ConstructionValiditySemantics.multiplication_certified,`Concise.ConstructionValiditySemantics.valid_representatives_of_formula,`Concise.ConstructionValiditySemantics.valid_representatives_of_accepted,`Concise.ConstructionValiditySemantics.addition_representatives,`Concise.ConstructionValiditySemantics.negation_representatives,`Concise.ConstructionValiditySemantics.subtraction_representatives,`Concise.ConstructionValiditySemantics.multiplication_representatives]
  for n in publicNames do
    unless names.contains n do throwError "Missing source theorem {n}"
  let graph := buildGraph env names
  let memo := collectAll graph
  for (n,node) in graph.nodes.toList do
    if node.kind == "missing" then throwError "Missing dependency {n}"
  let forbidden : Array Name := #[`Concise.ProjectiveArithmetic.add_valid,`Concise.ProjectiveArithmetic.neg_valid,`Concise.ProjectiveArithmetic.sub_valid,`Concise.ProjectiveArithmetic.mul_valid]
  let mut rows : Array Json := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes == sorted memo n do throwError "Builtin/memo mismatch {n}"
    unless axes.all (fun a => #[`Classical.choice,`Quot.sound,`propext].contains a) do throwError "Unexpected axiom {n}"
    for target in forbidden do
      unless (pathTo graph n target).isEmpty do throwError "Inherited recipe validity reachable {n} -> {target}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),("axioms",toJson (axes.map Name.toString)),("all_forbidden_absent",toJson true)]
  let specs : Array (Name × Array Name) := #[(`Concise.ConstructionValiditySemantics.unit_value_ne_zero,#[]),(`Concise.ConstructionValiditySemantics.coordinate_zero_of_vector_zero,#[]),(`Concise.ConstructionValiditySemantics.node_nonzero_of_formula,#[`Concise.ConstructionValidityCore.node_of_formula,`Concise.IncidenceCoordinates.construction_meaning,`Concise.IncidenceCoordinates.value_of_balanced,`Concise.ConstructionValiditySemantics.unit_value_ne_zero,`Concise.ConstructionValiditySemantics.coordinate_zero_of_vector_zero]),(`Concise.ConstructionValiditySemantics.valid_of_all_nodes,#[`Concise.ConstructionValiditySemantics.node_nonzero_of_formula]),(`Concise.ConstructionValiditySemantics.valid_of_formula,#[`Concise.ConstructionValiditySemantics.valid_of_all_nodes,`Concise.ConstructionValidityCore.formula_meaning]),(`Concise.ConstructionValiditySemantics.valid_of_accepted,#[`Concise.ConstructionValiditySemantics.valid_of_formula,`Concise.CubicCheckerCore.check_sound]),(`Concise.ConstructionValiditySemantics.addition_of_formula,#[`Concise.ConstructionValiditySemantics.valid_of_formula]),(`Concise.ConstructionValiditySemantics.negation_of_formula,#[`Concise.ConstructionValiditySemantics.valid_of_formula]),(`Concise.ConstructionValiditySemantics.subtraction_of_formula,#[`Concise.ConstructionValiditySemantics.valid_of_formula]),(`Concise.ConstructionValiditySemantics.multiplication_of_formula,#[`Concise.ConstructionValiditySemantics.valid_of_formula]),(`Concise.ConstructionValiditySemantics.addition_of_accepted,#[`Concise.ConstructionValiditySemantics.addition_of_formula,`Concise.CubicCheckerCore.check_sound]),(`Concise.ConstructionValiditySemantics.negation_of_accepted,#[`Concise.ConstructionValiditySemantics.negation_of_formula,`Concise.CubicCheckerCore.check_sound]),(`Concise.ConstructionValiditySemantics.subtraction_of_accepted,#[`Concise.ConstructionValiditySemantics.subtraction_of_formula,`Concise.CubicCheckerCore.check_sound]),(`Concise.ConstructionValiditySemantics.multiplication_of_accepted,#[`Concise.ConstructionValiditySemantics.multiplication_of_formula,`Concise.CubicCheckerCore.check_sound]),(`Concise.ConstructionValiditySemantics.addition_certified,#[`Concise.ConstructionValiditySemantics.addition_of_accepted,`Concise.ConstructionValidityCore.addition_accepted]),(`Concise.ConstructionValiditySemantics.negation_certified,#[`Concise.ConstructionValiditySemantics.negation_of_accepted,`Concise.ConstructionValidityCore.negation_accepted]),(`Concise.ConstructionValiditySemantics.subtraction_certified,#[`Concise.ConstructionValiditySemantics.subtraction_of_accepted,`Concise.ConstructionValidityCore.subtraction_accepted]),(`Concise.ConstructionValiditySemantics.multiplication_certified,#[`Concise.ConstructionValiditySemantics.multiplication_of_accepted,`Concise.ConstructionValidityCore.multiplication_accepted]),(`Concise.ConstructionValiditySemantics.valid_representatives_of_formula,#[`Concise.ProjectiveArithmetic.valid_representatives,`Concise.ConstructionValiditySemantics.valid_of_formula]),(`Concise.ConstructionValiditySemantics.valid_representatives_of_accepted,#[`Concise.ConstructionValiditySemantics.valid_representatives_of_formula,`Concise.CubicCheckerCore.check_sound]),(`Concise.ConstructionValiditySemantics.addition_representatives,#[`Concise.ProjectiveArithmetic.valid_representatives,`Concise.ConstructionValiditySemantics.addition_certified]),(`Concise.ConstructionValiditySemantics.negation_representatives,#[`Concise.ProjectiveArithmetic.valid_representatives,`Concise.ConstructionValiditySemantics.negation_certified]),(`Concise.ConstructionValiditySemantics.subtraction_representatives,#[`Concise.ProjectiveArithmetic.valid_representatives,`Concise.ConstructionValiditySemantics.subtraction_certified]),(`Concise.ConstructionValiditySemantics.multiplication_representatives,#[`Concise.ProjectiveArithmetic.valid_representatives,`Concise.ConstructionValiditySemantics.multiplication_certified])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo graph root target
      if path.isEmpty then throwError "Missing required route {root} -> {target}"
      paths := paths.push <| Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))]
    routes := routes.push <| Json.mkObj [("root",toJson root.toString),("required",toJson paths),("forbidden_absent",toJson (forbidden.map Name.toString)),("passed",toJson true)]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/semantics/owned-routes-audit.json" (Json.pretty <| Json.mkObj [("status",toJson "passed"),("owned_count",toJson names.size),("source_theorems",toJson publicNames.size),("all_builtin_memo_equal",toJson true),("rows",toJson rows),("routes",toJson routes)])
  logInfo m!"Semantics ownership and routes passed: {names.size} owners, {routes.size} routes"
