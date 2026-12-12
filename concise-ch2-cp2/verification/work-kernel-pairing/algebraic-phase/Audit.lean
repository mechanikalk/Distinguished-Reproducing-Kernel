import Concise.PhaseRecovery
import AlgebraicPhase
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace AlgebraicPhaseAudit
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



end AlgebraicPhaseAudit

open Lean Elab Command AlgebraicPhaseAudit in
run_cmd do
  let env ← getEnv
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-kernel-pairing/algebraic-phase"
  let oldName := `Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes
  let newName := `Concise.AlgebraicPhase.form_eq_of_anchor_ball_cubes
  let some old := env.find? oldName | throwError "Missing old theorem"
  let some new := env.find? newName | throwError "Missing new theorem"
  unless old.type == new.type && old.levelParams == new.levelParams &&
      (direct env oldName).kind == "theorem" && (direct env newName).kind == "theorem" do
    throwError "Original theorem statement/universes/kind changed"
  unless old.value? (allowOpaque := true) != new.value? (allowOpaque := true) do
    throwError "Expected a genuinely new proof"
  let mut owned : Array Name := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    if env.header.moduleNames[idx]! == `AlgebraicPhase then owned := owned.push n
  owned := owned.qsort Name.lt
  unless owned.contains newName && owned.contains `Concise.AlgebraicPhase.quadratic_of_six_cube_samples do
    throwError "Missing finite interpolation proofs"
  let roots := owned.push oldName
  let graph := buildGraph env roots
  let memo := collectAll graph
  let mut axioms : Array Json := #[]
  for name in roots do
    let builtin := (← collectAxioms name).qsort Name.lt
    let cached := sorted memo name
    unless builtin == cached && builtin.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
      throwError "Axiom mismatch or unexpected axiom {name}"
    axioms := axioms.push <| Json.mkObj [("name", toJson name.toString),
      ("kind", toJson (direct env name).kind), ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
  unless sorted memo oldName == sorted memo newName do throwError "Replacement axiom set differs"
  let oldGraph := buildGraph env #[oldName]
  let newGraph := buildGraph env #[newName]
  let required := #[`Concise.AlgebraicPhase.quadratic_of_six_cube_samples,
    `Concise.NoncompactPairing.opposite_scales_in_ball, `Concise.NoncompactPairing.affine_diagonal_expand,
    `Concise.PairingRecovery.form_eq_of_affine_diagonal]
  let forbidden := #[oldName, `ContinuousAt.eventually_ne, `Metric.eventually_nhds_iff,
    `Filter.Eventually.filter_mono, `Continuous.continuousAt]
  unless required.all newGraph.nodes.contains do throwError "Missing algebraic proof supplier"
  let forbiddenHits := forbidden.filter newGraph.nodes.contains
  let diagnostic (names : Array Name) := names.filter fun n =>
    ["Continuous", "Filter.", "TopologicalSpace", "Metric.", "Normed"].any
      (fun stem => n.toString.startsWith stem)
  let mut directRows : Array Json := #[]
  for name in roots do
    let some info := env.find? name | throwError "Missing root"
    let body := ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    directRows := directRows.push <| Json.mkObj [("name", toJson name.toString),
      ("type_references", toJson (info.type.getUsedConstants.map Name.toString)),
      ("body_references", toJson (body.map Name.toString))]
  let mut graphRows : Array Json := #[]
  for name in graph.names do
    let some info := env.find? name | throwError "Missing closure constant {name}"
    let body := ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name", toJson name.toString),
      ("type_references", toJson (info.type.getUsedConstants.map Name.toString)),
      ("body_references", toJson (body.map Name.toString)),
      ("dependencies", toJson ((direct env name).dependencies.map Name.toString))]
  IO.FS.writeFile (directory / "full-imported-graph.json") (Json.arr graphRows).pretty
  IO.FS.writeFile (directory / "focused-audit.json") (Json.pretty <| Json.mkObj [
    ("status", toJson (if forbiddenHits.isEmpty then "passed" else "failed-named-exclusion")),
    ("owned_count", toJson owned.size),
    ("owned_names", toJson (owned.map Name.toString)), ("axiom_rows", Json.arr axioms),
    ("same_raw_type", toJson true), ("same_universes_and_kind", toJson true),
    ("different_proof_body", toJson true), ("old_new_axiom_sets_equal", toJson true),
    ("required_present", toJson (required.map Name.toString)),
    ("forbidden_absent", toJson ((forbidden.filter (fun n => !newGraph.nodes.contains n)).map Name.toString)),
    ("forbidden_present", toJson (forbiddenHits.map Name.toString)),
    ("old_forbidden_suppliers_present", toJson ((forbidden.filter oldGraph.nodes.contains).map Name.toString)),
    ("old_full_closure_count", toJson oldGraph.names.size),
    ("new_full_closure_count", toJson newGraph.names.size),
    ("old_topological_name_diagnostics", toJson ((diagnostic oldGraph.names).map Name.toString)),
    ("new_topological_name_diagnostics", toJson ((diagnostic newGraph.names).map Name.toString)),
    ("direct_reference_rows", Json.arr directRows),
    ("scope", toJson "Exact original statement and universe preservation for a separate finite-sample theorem. All declarations owned by the experimental module have fresh builtin/memo AX checks. Absence concerns the named continuity/neighborhood proof suppliers; scalar/norm/ordered-field structures and imported modules remain. No fixed119 source changes or integration is claimed.")])
  unless forbiddenHits.isEmpty do throwError "Continuity-name exclusion failed: {forbiddenHits}"
  logInfo m!"Same raw statement; {owned.size} experimental owners plus old root AX checked; finite algebraic route passed"
