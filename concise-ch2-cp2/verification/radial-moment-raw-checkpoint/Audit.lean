import Lean
import RadialSourceDraft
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
  let mods := #[`RadialMomentDraft, `RadialGeodesicDraft, `RadialSourceDraft]
  let mut names : Array Name := #[]
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if mods.contains env.header.moduleNames[idx]! then names := names.push name
  unless names.size ≥ 48 do throwError "Incomplete owned inventory"
  let graph := buildGraph env names
  let memo := collectAll graph
  for n in graph.names do
    if n.toString.contains "MetricFromKernel" || n.toString.contains "CH2Distance" then
      throwError "Forbidden assumed/inherited metric supplier {n}"
  let mut rows : Array Json := #[]
  for name in names do
    let axs := (← collectAxioms name).qsort Name.lt
    unless axs == sorted memo name do throwError "Builtin/memo discrepancy {name}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "Unexpected axiom {name}: {ax}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    let some info := env.checked.get.find? name | throwError "Missing constant"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("module",toJson env.header.moduleNames[idx]!.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | _ => "other")),
      ("axioms",toJson (axs.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2RadialMoment/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[
    (`Concise.RadialMomentDraft.radial_affine_formula, #[`Concise.AffineStabilizerMoment.centralFrame_readout_real, `Concise.AffineStabilizerMoment.centralFrame, `Concise.ProjectorCovariance.rayMoment]),
    (`Concise.RadialMomentDraft.compact_radial_moment, #[`Concise.SignedMetricReadout.compact_metric_readout, `Concise.RadialMomentDraft.radial_affine_formula, `Concise.RadialMomentDraft.compactRadius]),
    (`Concise.RadialMomentDraft.noncompact_radial_moment, #[`Concise.SignedMetricReadout.noncompact_metric_readout, `Concise.RadialMomentDraft.radial_affine_formula, `Concise.RadialMomentDraft.noncompactRadius]),
    (`Concise.RadialMomentDraft.compactCurve_distance, #[`Concise.RadialMomentDraft.radialLift_pairing, `Concise.RadialMomentDraft.compactCurve_overlap, `Concise.RadialMomentDraft.compactRadialMetric, `Concise.CompactAngularDistance.angularDistance_triangle]),
    (`Concise.RadialMomentDraft.hyperbolicCurve_distance, #[`Concise.RadialMomentDraft.radialLift_pairing, `Concise.RadialMomentDraft.hyperbolicCurve_overlap, `Concise.HyperbolicMetric.positiveMetric, `Concise.HyperbolicMetric.distance_triangle]),
    (`Concise.RadialMomentDraft.compact_radial_geodesic, #[`Concise.RadialMomentDraft.exists_unit_direction, `Concise.RadialMomentDraft.compactCurve_affine, `Concise.RadialMomentDraft.compactCurve_distance, `Concise.RadialMomentDraft.rho_eq_tan_radius]),
    (`Concise.RadialMomentDraft.hyperbolic_radial_geodesic, #[`Concise.RadialMomentDraft.exists_unit_direction, `Concise.RadialMomentDraft.hyperbolicCurve_affine, `Concise.RadialMomentDraft.hyperbolicCurve_distance, `Concise.RadialMomentDraft.rho_eq_tanh_radius]),
    (`Concise.RadialMomentDraft.radial_moment_forms, #[`Concise.RadialMomentDraft.radial_affine_formula, `Concise.RadialMomentDraft.compact_radial_moment, `Concise.RadialMomentDraft.noncompact_radial_moment, `Concise.RadialMomentDraft.rho_eq_tan_radius, `Concise.RadialMomentDraft.rho_eq_tanh_radius])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let g := buildGraph env #[root]
    for n in required do
      unless g.nodes.contains n do throwError "Missing required path {root} -> {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2RadialMoment/routes.json" (Json.arr routes).pretty
  logInfo m!"All {names.size} owned declarations standard-three-only; memo/builtin exact; {routes.size} routes passed"
set_option pp.universes true
#check @Concise.RadialMomentDraft.rho
#check @Concise.RadialMomentDraft.moment
#check @Concise.RadialMomentDraft.compactRadius
#check @Concise.RadialMomentDraft.origin
#check @Concise.RadialMomentDraft.noncompactRadius
#check @Concise.RadialMomentDraft.energy_eq
#check @Concise.RadialMomentDraft.energy_coordinates
#check @Concise.RadialMomentDraft.origin_modulus
#check @Concise.RadialMomentDraft.radial_affine_formula
#check @Concise.RadialMomentDraft.compact_radial_cos_sq
#check @Concise.RadialMomentDraft.compact_radial_moment
#check @Concise.RadialMomentDraft.noncompact_radial_cosh_sq
#check @Concise.RadialMomentDraft.noncompact_radial_moment
#check @Concise.RadialMomentDraft.compactRadius_eq_arctan
#check @Concise.RadialMomentDraft.rho_eq_tan_radius
#check @Concise.RadialMomentDraft.noncompactRadius_nonneg
#check @Concise.RadialMomentDraft.rho_eq_tanh_radius
#check @Concise.RadialMomentDraft.compactRadialMetric
#check @Concise.RadialMomentDraft.compactRadius_actual_dist
#check @Concise.RadialMomentDraft.noncompactRadius_actual_dist
#check @Concise.RadialMomentDraft.radialLift
#check @Concise.RadialMomentDraft.radialLift_pairing
#check @Concise.RadialMomentDraft.compactLift
#check @Concise.RadialMomentDraft.hyperbolicLift
#check @Concise.RadialMomentDraft.compactLift_pairing
#check @Concise.RadialMomentDraft.hyperbolicLift_pairing
#check @Concise.RadialMomentDraft.compactLift_unit
#check @Concise.RadialMomentDraft.hyperbolicLift_unit
#check @Concise.RadialMomentDraft.compactLift_nonzero
#check @Concise.RadialMomentDraft.hyperbolicLift_positive
#check @Concise.RadialMomentDraft.compactCurve
#check @Concise.RadialMomentDraft.hyperbolicCurve
#check @Concise.RadialMomentDraft.compactLift_energy
#check @Concise.RadialMomentDraft.hyperbolicLift_energy
#check @Concise.RadialMomentDraft.compactCurve_overlap
#check @Concise.RadialMomentDraft.hyperbolicCurve_overlap
#check @Concise.RadialMomentDraft.compactCurve_distance
#check @Concise.RadialMomentDraft.hyperbolicCurve_distance
#check @Concise.RadialMomentDraft.energy_smul
#check @Concise.RadialMomentDraft.compactCurve_affine
#check @Concise.RadialMomentDraft.hyperbolicCurve_ball
#check @Concise.RadialMomentDraft.hyperbolicCurve_affine
#check @Concise.RadialMomentDraft.exists_unit_direction
#check @Concise.RadialMomentDraft.compactRadius_mem
#check @Concise.RadialMomentDraft.compactCurve_zero
#check @Concise.RadialMomentDraft.hyperbolicCurve_zero
#check @Concise.RadialMomentDraft.compact_radial_geodesic
#check @Concise.RadialMomentDraft.hyperbolic_radial_geodesic
#check @Concise.RadialMomentDraft.radial_moment_forms
