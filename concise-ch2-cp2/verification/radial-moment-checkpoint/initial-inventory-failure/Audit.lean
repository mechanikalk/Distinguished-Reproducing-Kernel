import Lean
import Concise.RadialMoment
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
  let mods := #[`Concise.RadialMoment]
  let mut names : Array Name := #[]
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if mods.contains env.header.moduleNames[idx]! then names := names.push name
  unless names.size == 76 do throwError "Incomplete owned inventory"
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
  IO.FS.writeFile "/private/tmp/CH2RadialMomentIntegration/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[
    (`Concise.RadialMoment.radial_affine_formula, #[`Concise.AffineStabilizerMoment.centralFrame_readout_real, `Concise.AffineStabilizerMoment.centralFrame, `Concise.ProjectorCovariance.rayMoment]),
    (`Concise.RadialMoment.compact_radial_moment, #[`Concise.SignedMetricReadout.compact_metric_readout, `Concise.RadialMoment.radial_affine_formula, `Concise.RadialMoment.compactRadius]),
    (`Concise.RadialMoment.noncompact_radial_moment, #[`Concise.SignedMetricReadout.noncompact_metric_readout, `Concise.RadialMoment.radial_affine_formula, `Concise.RadialMoment.noncompactRadius]),
    (`Concise.RadialMoment.compactCurve_distance, #[`Concise.RadialMoment.radialLift_pairing, `Concise.RadialMoment.compactCurve_overlap, `Concise.RadialMoment.compactRadialMetric, `Concise.CompactAngularDistance.angularDistance_triangle]),
    (`Concise.RadialMoment.hyperbolicCurve_distance, #[`Concise.RadialMoment.radialLift_pairing, `Concise.RadialMoment.hyperbolicCurve_overlap, `Concise.HyperbolicMetric.positiveMetric, `Concise.HyperbolicMetric.distance_triangle]),
    (`Concise.RadialMoment.compact_radial_geodesic, #[`Concise.RadialMoment.exists_unit_direction, `Concise.RadialMoment.compactCurve_affine, `Concise.RadialMoment.compactCurve_distance, `Concise.RadialMoment.rho_eq_tan_radius]),
    (`Concise.RadialMoment.hyperbolic_radial_geodesic, #[`Concise.RadialMoment.exists_unit_direction, `Concise.RadialMoment.hyperbolicCurve_affine, `Concise.RadialMoment.hyperbolicCurve_distance, `Concise.RadialMoment.rho_eq_tanh_radius]),
    (`Concise.RadialMoment.radial_moment_forms, #[`Concise.RadialMoment.radial_affine_formula, `Concise.RadialMoment.compact_radial_moment, `Concise.RadialMoment.noncompact_radial_moment, `Concise.RadialMoment.rho_eq_tan_radius, `Concise.RadialMoment.rho_eq_tanh_radius])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let g := buildGraph env #[root]
    for n in required do
      unless g.nodes.contains n do throwError "Missing required path {root} -> {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2RadialMomentIntegration/routes.json" (Json.arr routes).pretty
  logInfo m!"All {names.size} owned declarations standard-three-only; memo/builtin exact; {routes.size} routes passed"
set_option pp.universes true
#check @Concise.RadialMoment.rho
#check @Concise.RadialMoment.moment
#check @Concise.RadialMoment.compactRadius
#check @Concise.RadialMoment.origin
#check @Concise.RadialMoment.noncompactRadius
#check @Concise.RadialMoment.energy_eq
#check @Concise.RadialMoment.energy_coordinates
#check @Concise.RadialMoment.origin_modulus
#check @Concise.RadialMoment.radial_affine_formula
#check @Concise.RadialMoment.compact_radial_cos_sq
#check @Concise.RadialMoment.compact_radial_moment
#check @Concise.RadialMoment.noncompact_radial_cosh_sq
#check @Concise.RadialMoment.noncompact_radial_moment
#check @Concise.RadialMoment.compactRadius_eq_arctan
#check @Concise.RadialMoment.rho_eq_tan_radius
#check @Concise.RadialMoment.noncompactRadius_nonneg
#check @Concise.RadialMoment.rho_eq_tanh_radius
#check @Concise.RadialMoment.compactRadialMetric
#check @Concise.RadialMoment.compactRadius_actual_dist
#check @Concise.RadialMoment.noncompactRadius_actual_dist
#check @Concise.RadialMoment.radialLift
#check @Concise.RadialMoment.radialLift_pairing
#check @Concise.RadialMoment.compactLift
#check @Concise.RadialMoment.hyperbolicLift
#check @Concise.RadialMoment.compactLift_pairing
#check @Concise.RadialMoment.hyperbolicLift_pairing
#check @Concise.RadialMoment.compactLift_unit
#check @Concise.RadialMoment.hyperbolicLift_unit
#check @Concise.RadialMoment.compactLift_nonzero
#check @Concise.RadialMoment.hyperbolicLift_positive
#check @Concise.RadialMoment.compactCurve
#check @Concise.RadialMoment.hyperbolicCurve
#check @Concise.RadialMoment.compactLift_energy
#check @Concise.RadialMoment.hyperbolicLift_energy
#check @Concise.RadialMoment.compactCurve_overlap
#check @Concise.RadialMoment.hyperbolicCurve_overlap
#check @Concise.RadialMoment.compactCurve_distance
#check @Concise.RadialMoment.hyperbolicCurve_distance
#check @Concise.RadialMoment.energy_smul
#check @Concise.RadialMoment.compactCurve_affine
#check @Concise.RadialMoment.hyperbolicCurve_ball
#check @Concise.RadialMoment.hyperbolicCurve_affine
#check @Concise.RadialMoment.exists_unit_direction
#check @Concise.RadialMoment.compactRadius_mem
#check @Concise.RadialMoment.compactCurve_zero
#check @Concise.RadialMoment.hyperbolicCurve_zero
#check @Concise.RadialMoment.compact_radial_geodesic
#check @Concise.RadialMoment.hyperbolic_radial_geodesic
#check @Concise.RadialMoment.radial_moment_forms

open Lean Elab Command
namespace RadialExport

def normName (n : Name) : Name :=
  (n.toString.replace "Concise.RadialMomentDraft." "Concise.RadialMoment.").toName

def levelJson : Level → Json
  | .zero => toJson (["zero"] : List String)
  | .succ a => Json.arr #[toJson "succ", levelJson a]
  | .max a b => Json.arr #[toJson "max", levelJson a, levelJson b]
  | .imax a b => Json.arr #[toJson "imax", levelJson a, levelJson b]
  | .param n => Json.arr #[toJson "param", toJson n.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]

partial def exprJson : Expr → Json
  | .bvar n => Json.arr #[toJson "bvar", toJson n]
  | .fvar n => Json.arr #[toJson "fvar", toJson n.name.toString]
  | .mvar n => Json.arr #[toJson "mvar", toJson n.name.toString]
  | .sort u => Json.arr #[toJson "sort", levelJson u]
  | .const n us => Json.arr #[toJson "const", toJson (normName n).toString, toJson (us.map levelJson)]
  | .app f a => Json.arr #[toJson "app", exprJson f, exprJson a]
  | .lam _ t b bi => Json.arr #[toJson "lam", toJson (reprStr bi), exprJson t, exprJson b]
  | .forallE _ t b bi => Json.arr #[toJson "forall", toJson (reprStr bi), exprJson t, exprJson b]
  | .letE _ t v b nd => Json.arr #[toJson "let", toJson nd, exprJson t, exprJson v, exprJson b]
  | .lit (.natVal n) => Json.arr #[toJson "nat", toJson n]
  | .lit (.strVal s) => Json.arr #[toJson "string", toJson s]
  | .mdata _ b => exprJson b
  | .proj n i b => Json.arr #[toJson "proj", toJson (normName n).toString, toJson i, exprJson b]

def value? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`Concise.RadialMoment]
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner  do continue
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("normalized_name",toJson (normName name).toString),("owner",toJson owner.toString),
      ("type",exprJson info.type),("universes",toJson (info.levelParams.map Name.toString)),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | _ => "other")),
      ("value",((value? info).map exprJson).getD Json.null)])
  IO.FS.writeFile "/private/tmp/CH2RadialMomentIntegration/canonical-raw.json" (Json.arr rows).compress
  logInfo m!"Exported {rows.size} declarations"
end RadialExport
