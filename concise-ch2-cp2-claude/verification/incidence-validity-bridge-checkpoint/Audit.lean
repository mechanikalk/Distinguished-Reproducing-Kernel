import Concise.IncidenceValidity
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
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `Concise.IncidenceValidity then some n else none).toArray.qsort Name.lt
  unless names.size == 16 do throwError "Unexpected concise validity census {names.size}"
  let graph := buildGraph env names
  let memo := collectAll graph
  let forbidden := #[`Concise.ProjectiveArithmetic.add_valid,`Concise.ProjectiveArithmetic.neg_valid,
    `Concise.ProjectiveArithmetic.sub_valid,`Concise.ProjectiveArithmetic.mul_valid,
    `Concise.IncidenceCoordinates.addition_certified,`Concise.IncidenceCoordinates.multiplication_certified,
    `Concise.IncidenceNegSubCoordinates.negation_certified,`Concise.IncidenceNegSubCoordinates.subtraction_certified,
    `Concise.IncidenceCertificateCore.additionCertificate,`Concise.IncidenceCertificateCore.multiplicationCertificate,
    `Concise.IncidenceNegSubCore.negationCertificate,`Concise.IncidenceNegSubCore.subtractionCertificate,
    `Concise.ProjectiveReciprocal.reciprocal_valid,`Concise.ProjectiveReciprocal.division_valid,
    `Concise.IncidenceReciprocalCoordinates.reciprocal_certified,`Concise.IncidenceReciprocalCoordinates.division_certified,
    `Concise.IncidenceReciprocalCore.reciprocalCertificate,`Concise.IncidenceReciprocalCore.divisionCertificate,
    `sorryAx]
  for n in forbidden do
    unless env.contains n do throwError "Unknown existing forbidden {n}"
  let mut rows : Array Json := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    unless axes == sorted memo n do throwError "Builtin/memo mismatch {n}"
    unless axes.all (#[`propext,`Quot.sound,`Classical.choice].contains ·) do
      throwError "Unexpected axiom {n}: {axes}"
    let closure := buildGraph env #[n]
    for dep in closure.names do
      if (direct env dep).kind == "missing" then throwError "Unresolved dependency {dep}"
      let text := dep.toString
      if forbidden.contains dep || text.startsWith "Concise.ConstructionValidityCore." ||
          text.startsWith "Concise.ConstructionValiditySemantics." ||
          text.startsWith "Concise.ConstructionValiditySolution." then
        throwError "Forbidden dependency {n} -> {dep}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
      ("axioms",toJson (axes.map Name.toString)),("dependency_count",toJson closure.names.size)]
  let specs : Array (Name × Array Name) := #[
    (`Concise.IncidenceValidity.valid_iff_nonzero,#[`Concise.IncidenceValidity.valid_of_nonzero,
      `Concise.ProjectiveArithmetic.Construction.valid_nonzero]),
    (`Concise.IncidenceValidity.addition_of_formula,#[`Concise.IncidenceValidity.valid_of_nonzero,
      `Concise.IncidenceCoordinates.addition_of_formula,`Concise.IncidenceCoordinates.construction_meaning]),
    (`Concise.IncidenceValidity.multiplication_of_formula,#[`Concise.IncidenceValidity.valid_of_nonzero,
      `Concise.IncidenceCoordinates.multiplication_of_formula,`Concise.IncidenceCoordinates.construction_meaning]),
    (`Concise.IncidenceValidity.negation_of_formula,#[`Concise.IncidenceValidity.valid_of_nonzero,
      `Concise.IncidenceNegSubCoordinates.negation_of_formula,`Concise.IncidenceCoordinates.construction_meaning]),
    (`Concise.IncidenceValidity.subtraction_of_formula,#[`Concise.IncidenceValidity.valid_of_nonzero,
      `Concise.IncidenceNegSubCoordinates.subtraction_of_formula,`Concise.IncidenceCoordinates.construction_meaning]),
    (`Concise.IncidenceValidity.addition_of_accepted,#[`Concise.IncidenceValidity.addition_of_formula,`Concise.CubicCheckerCore.check_sound]),
    (`Concise.IncidenceValidity.multiplication_of_accepted,#[`Concise.IncidenceValidity.multiplication_of_formula,`Concise.CubicCheckerCore.check_sound]),
    (`Concise.IncidenceValidity.negation_of_accepted,#[`Concise.IncidenceValidity.negation_of_formula,`Concise.CubicCheckerCore.check_sound]),
    (`Concise.IncidenceValidity.subtraction_of_accepted,#[`Concise.IncidenceValidity.subtraction_of_formula,`Concise.CubicCheckerCore.check_sound])]
  let specs := specs ++ #[
    (`Concise.IncidenceValidity.reciprocal_of_formula,#[`Concise.IncidenceValidity.valid_of_nonzero,
      `Concise.IncidenceReciprocalCoordinates.reciprocal_of_formula,`Concise.IncidenceCoordinates.construction_meaning]),
    (`Concise.IncidenceValidity.division_valid_iff_of_formula,#[`Concise.IncidenceValidity.valid_iff_nonzero,
      `Concise.IncidenceReciprocalCoordinates.division_of_formula]),
    (`Concise.IncidenceValidity.division_of_formula,#[`Concise.IncidenceValidity.valid_of_nonzero,
      `Concise.IncidenceReciprocalCoordinates.division_of_formula,`Concise.IncidenceCoordinates.construction_meaning]),
    (`Concise.IncidenceValidity.reciprocal_of_accepted,#[`Concise.IncidenceValidity.reciprocal_of_formula,`Concise.CubicCheckerCore.check_sound]),
    (`Concise.IncidenceValidity.division_of_accepted,#[`Concise.IncidenceValidity.division_of_formula,`Concise.CubicCheckerCore.check_sound])]
  unless (pathTo graph `Concise.IncidenceValidity.division_of_formula `Concise.IncidenceValidity.division_valid_iff_of_formula).isEmpty do
    throwError "Finite division unnecessarily depends on the classical disjunctive-domain proof"

  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo graph root target
      if path.isEmpty then throwError "Missing required path {root} -> {target}"
      paths := paths.push <| Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))]
    routes := routes.push <| Json.mkObj [("root",toJson root.toString),("required_paths",toJson paths)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/concise-bridge/owned-axioms.json" <| Json.pretty <| toJson rows
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/concise-bridge/routes.json" <| Json.pretty <| toJson routes
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/concise-bridge/audit-summary.json" <| Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson names.size),("route_count",toJson routes.size),
    ("all_builtin_memo_equal",toJson true),("forbidden_absent_from_all_owned",toJson (forbidden.map Name.toString)),
    ("unpromoted_per_node_modules_absent",toJson true),("missing_graph_nodes",toJson (0:Nat))]
  logInfo m!"Concise validity {names.size} owners and {routes.size} routes passed."
