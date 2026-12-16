import Lean
import PhaseRecovery
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace PhaseAudit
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


def reachable (graph : Graph) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let n := pending[cursor]!
    cursor := cursor + 1
    if seen.contains n then continue
    seen := seen.insert n
    pending := pending ++ ((graph.nodes.find? n).map Node.dependencies).getD #[]
  return seen
def headers : Array Name := #[`Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes,`Concise.PhaseRecovery.BallKernelCompatible,`Concise.PhaseRecovery.kernel_diagonal_cubes,`Concise.PhaseRecovery.signed_anchor,`Concise.PhaseRecovery.kernel_anchor_cube,`Concise.PhaseRecovery.kernel_anchor_nonzero,`Concise.PhaseRecovery.kernel_pairing_phase,`Concise.PhaseRecovery.kernel_compatible_of_phase,`Concise.PhaseRecovery.kernel_pairing_classification,`Concise.PhaseRecovery.kernel_pairing_normalized,`Concise.PhaseRecovery.kernel_normalized_hermitian,`Concise.PhaseRecovery.projector_scalar,`Concise.PhaseRecovery.kernel_projector,`Concise.PhaseRecovery.kernel_form_ratio,`Concise.PhaseRecovery.kernel_zero_iff,`Concise.PhaseRecovery.kernel_projection_exists_unique,`Concise.PhaseRecovery.kernel_quadrance_spread]
def oldSuppliers : Array Name := #[`Concise.PairingRecovery.real_cube_injective,`Concise.PairingRecovery.compact_kernel_pairing_unique,`Concise.PairingRecovery.form_eq_of_diagonal_cubes,`Concise.NoncompactPairing.noncompact_kernel_pairing_unique,`Concise.NoncompactPairing.noncompact_kernel_pairing_exists_unique]
def coreRoots : Array Name := #[`Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes,`Concise.PhaseRecovery.kernel_diagonal_cubes,`Concise.PhaseRecovery.kernel_anchor_cube,`Concise.PhaseRecovery.kernel_anchor_nonzero,`Concise.PhaseRecovery.kernel_pairing_phase,`Concise.PhaseRecovery.kernel_compatible_of_phase,`Concise.PhaseRecovery.kernel_pairing_classification,`Concise.PhaseRecovery.kernel_pairing_normalized]
def routeSpecs : Array (Name × Array Name) := #[(`Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes,#[`ContinuousAt.eventually_ne,`Concise.NoncompactPairing.affine_diagonal_expand,`Concise.PairingRecovery.form_eq_of_affine_diagonal]),(`Concise.PhaseRecovery.kernel_pairing_phase,#[`Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes,`Concise.PhaseRecovery.kernel_anchor_cube,`Concise.PhaseRecovery.kernel_diagonal_cubes]),(`Concise.PhaseRecovery.kernel_pairing_classification,#[`Concise.PhaseRecovery.kernel_pairing_phase,`Concise.PhaseRecovery.kernel_compatible_of_phase]),(`Concise.PhaseRecovery.kernel_pairing_normalized,#[`Concise.PhaseRecovery.kernel_pairing_phase,`Concise.PhaseRecovery.kernel_anchor_nonzero]),(`Concise.PhaseRecovery.kernel_normalized_hermitian,#[`Concise.PhaseRecovery.kernel_pairing_normalized,`Concise.GenericTraceProjectors.signedForm_hermitian]),(`Concise.PhaseRecovery.kernel_projector,#[`Concise.PhaseRecovery.kernel_pairing_phase,`Concise.PhaseRecovery.projector_scalar]),(`Concise.PhaseRecovery.kernel_form_ratio,#[`Concise.PhaseRecovery.kernel_pairing_phase,`Concise.PhaseRecovery.kernel_anchor_nonzero]),(`Concise.PhaseRecovery.kernel_projection_exists_unique,#[`Concise.PhaseRecovery.kernel_zero_iff,`Concise.QuadranceSpread.projection_exists_unique]),(`Concise.PhaseRecovery.kernel_quadrance_spread,#[`Concise.PhaseRecovery.kernel_projector,`Concise.PhaseRecovery.kernel_form_ratio,`Concise.QuadranceSpread.quadrance,`Concise.QuadranceSpread.pointLineSpread])]
end PhaseAudit
open Lean Elab Command PhaseAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do throwError "Wrong toolchain"
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `PhaseRecovery then some n else none).toArray.qsort Name.lt
  for n in headers do
    unless names.contains n do throwError "Missing phase source declaration {n}"
  for n in oldSuppliers do
    unless env.contains n do throwError "Unknown forbidden supplier {n}"
  let graph := buildGraph env names
  let memo := collectAll graph
  let mut axioms : Array Json := #[]
  for n in names do
    let builtin := (← collectAxioms n).qsort Name.lt
    let cached := sorted memo n
    unless builtin == cached do throwError "Builtin/memo disagreement {n}"
    unless builtin.all (#[``propext,``Classical.choice,``Quot.sound].contains ·) do throwError "Unexpected axiom {n}:{builtin}"
    let found := oldSuppliers.filter (reachable graph n).contains
    unless found.isEmpty do throwError "Old Hermitian-class uniqueness supplies new phase proof {n}:{found}"
    let some info := env.find? n | throwError "Missing owned declaration"
    let bodyRefs := match info.value? (allowOpaque := true) with | some e => e.getUsedConstants | none => #[]
    axioms := axioms.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
      ("builtin_axioms",toJson (builtin.map Name.toString)),("memoized_axioms",toJson (cached.map Name.toString)),
      ("equal",toJson true),("type_references",toJson (info.type.getUsedConstants.map Name.toString)),
      ("body_references",toJson (bodyRefs.map Name.toString)),("old_hermitian_suppliers_reached",toJson (found.map Name.toString))]
  let mut core : Array Json := #[]
  for root in coreRoots do
    let reached := reachable graph root
    let forbidden := graph.names.filter fun n => reached.contains n && (
      n.toString.startsWith "Concise.QuadranceSpread." || n.toString.startsWith "Concise.TraceProjectors." ||
      #[`Concise.GenericTraceProjectors.projector,`Concise.GenericTraceProjectors.rankOne,
        `Concise.GenericTraceProjectors.functional,`Concise.GenericTraceProjectors.centered].contains n)
    unless forbidden.isEmpty do throwError "Projection/quadrance/spread circularity {root}:{forbidden}"
    core := core.push <| Json.mkObj [("root",toJson root.toString),("full_imported_closure_count",toJson reached.size),
      ("projection_quadrance_spread_dependencies",toJson (forbidden.map Name.toString))]
  let mut routes : Array Json := #[]
  for (root,required) in routeSpecs do
    let reached := reachable graph root
    for n in required do
      unless env.contains n && reached.contains n do throwError "Missing phase route {root}:{n}"
    routes := routes.push <| Json.mkObj [("root",toJson root.toString),
      ("required_present",toJson (required.map Name.toString)),("full_imported_closure_count",toJson reached.size)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-kernel-pairing/phase-recovery/owned-audit.json" <| Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson names.size),("source_headers_checked",toJson headers.size),
    ("full_graph_nodes",toJson graph.names.size),("full_graph_edges",toJson graph.edgeCount),
    ("rows",Json.arr axioms),("core_no_projection_routes",Json.arr core),("routes",Json.arr routes),
    ("old_hermitian_uniqueness_suppliers_absent",toJson (oldSuppliers.map Name.toString)),
    ("scope",toJson "Every compiled phase-owned declaration, including private/generated, audited by built-in and memoized checked-kernel traversal. Full imported TYPE/BODY closures. The core pairing classification does not use projector/quadrance/spread or the old Hermitian-class uniqueness proofs.")]
  logInfo m!"All {names.size} phase-owned declarations audited; {core.size} core exclusions and {routes.size} positive route requirements passed"
set_option pp.universes true
set_option format.width 160
#check Concise.PhaseRecovery.form_eq_of_anchor_ball_cubes
#check Concise.PhaseRecovery.BallKernelCompatible
#check Concise.PhaseRecovery.kernel_diagonal_cubes
#check Concise.PhaseRecovery.signed_anchor
#check Concise.PhaseRecovery.kernel_anchor_cube
#check Concise.PhaseRecovery.kernel_anchor_nonzero
#check Concise.PhaseRecovery.kernel_pairing_phase
#check Concise.PhaseRecovery.kernel_compatible_of_phase
#check Concise.PhaseRecovery.kernel_pairing_classification
#check Concise.PhaseRecovery.kernel_pairing_normalized
#check Concise.PhaseRecovery.kernel_normalized_hermitian
#check Concise.PhaseRecovery.projector_scalar
#check Concise.PhaseRecovery.kernel_projector
#check Concise.PhaseRecovery.kernel_form_ratio
#check Concise.PhaseRecovery.kernel_zero_iff
#check Concise.PhaseRecovery.kernel_projection_exists_unique
#check Concise.PhaseRecovery.kernel_quadrance_spread
