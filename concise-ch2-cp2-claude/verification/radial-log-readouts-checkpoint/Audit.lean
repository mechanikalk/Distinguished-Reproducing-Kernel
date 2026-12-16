import Lean
import Concise.RadialLogReadouts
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
 let mut names : Array Name := #[]
 for (n,_) in env.constants.toList do
  let some idx := env.getModuleIdxFor? n | continue
  if env.header.moduleNames[idx]! == `Concise.RadialLogReadouts then names := names.push n
 unless names.size == 26 do throwError "Incomplete own census"
 let graph := buildGraph env names
 let memo := collectAll graph
 for n in graph.names do
  if n.toString.contains "MetricFromKernel" || n.toString.contains "CH2Distance" then
   throwError "Forbidden assumed metric supplier {n}"
 let mut rows : Array Json := #[]
 for n in names do
  let axs := (← collectAxioms n).qsort Name.lt
  unless axs == sorted memo n do throwError "Builtin/memo mismatch {n}"
  for ax in axs do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {n}:{ax}"
  rows := rows.push (Json.mkObj [("name",toJson n.toString),("kind",toJson (direct env n).kind),
   ("axioms",toJson (axs.map Name.toString))])
 IO.FS.writeFile "/private/tmp/CH2RadialLogIntegration/owned-axioms.json" (Json.arr rows).pretty
 let specs : Array (Name × Array Name) := #[
 (`Concise.RadialLogReadouts.normalizer_valid, #[`Concise.RadialLogReadouts.rawKernel_diagonal,`Concise.RadialLogReadouts.diagonal_positive,`Drk.FPL.KernelJetCarrier.kernel]),
 (`Concise.RadialLogReadouts.normalized_origin_norm, #[`Concise.RadialLogReadouts.normalizedOverlap,`Concise.RadialLogReadouts.rawKernel_origin,`Concise.RadialLogReadouts.rawKernel_diagonal,`Drk.FPL.KernelJetCarrier.kernel_origin]),
 (`Concise.RadialLogReadouts.radial_contrast, #[`Concise.RadialLogReadouts.normalized_origin_norm,`Concise.RadialLogReadouts.diagonal_positive,`Real.log_sqrt,`Real.log_pow]),
 (`Concise.RadialLogReadouts.compact_log_readout, #[`Concise.RadialLogReadouts.compact_radial_contrast,`Concise.RadialMoment.compact_radial_cos_sq,`Concise.SignedMetricReadout.compact_metric_readout,`Concise.CompactAngularDistance.angularDistance]),
 (`Concise.RadialLogReadouts.noncompact_log_readout, #[`Concise.RadialLogReadouts.noncompact_radial_contrast,`Concise.RadialMoment.noncompact_radial_cosh_sq,`Concise.SignedMetricReadout.noncompact_metric_readout,`Concise.HyperbolicMetric.distance]),
 (`Concise.RadialLogReadouts.radial_contrast_pair, #[`Concise.RadialLogReadouts.compact_radial_contrast,`Concise.RadialLogReadouts.noncompact_radial_contrast,`Drk.FPL.KernelJetCarrier.kernel]),
 (`Concise.RadialLogReadouts.radial_geodesic_readouts, #[`Concise.RadialLogReadouts.compact_log_readout,`Concise.RadialLogReadouts.noncompact_log_readout,`Concise.RadialMoment.rho_eq_tan_radius,`Concise.RadialMoment.rho_eq_tanh_radius])]
 let mut routeRows : Array Json := #[]
 for (root,required) in specs do
  let g := buildGraph env #[root]
  let mut paths : Array Json := #[]
  for n in required do
   let p := pathTo g root n
   unless !p.isEmpty do throwError "Missing route {root}->{n}"
   paths := paths.push (Json.mkObj [("target",toJson n.toString),("path",toJson (p.map Name.toString))])
  routeRows := routeRows.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),("passed",toJson true)])
 IO.FS.writeFile "/private/tmp/CH2RadialLogIntegration/routes.json" (Json.arr routeRows).pretty
 logInfo m!"All {names.size} owned declarations standard-three-only; builtin/memo exact; {routeRows.size} routes passed"
set_option pp.universes true
#check @Concise.RadialLogReadouts.rawKernel
#check @Concise.RadialLogReadouts.base
#check @Concise.RadialLogReadouts.diagonalKernel
#check @Concise.RadialLogReadouts.normalizedOverlap
#check @Concise.RadialLogReadouts.rawKernel_signed
#check @Concise.RadialLogReadouts.rawKernel_diagonal
#check @Concise.RadialLogReadouts.base_positive
#check @Concise.RadialLogReadouts.diagonal_positive
#check @Concise.RadialLogReadouts.normalizer_valid
#check @Concise.RadialLogReadouts.rawKernel_origin
#check @Concise.RadialLogReadouts.normalized_origin
#check @Concise.RadialLogReadouts.normalized_origin_norm
#check @Concise.RadialLogReadouts.normalized_origin_nonzero
#check @Concise.RadialLogReadouts.radial_contrast
#check @Concise.RadialLogReadouts.compact_radial_contrast
#check @Concise.RadialLogReadouts.ball_physical
#check @Concise.RadialLogReadouts.noncompact_radial_contrast
#check @Concise.RadialLogReadouts.compact_log_readout
#check @Concise.RadialLogReadouts.noncompact_log_readout
#check @Concise.RadialLogReadouts.compact_sec_positive
#check @Concise.RadialLogReadouts.radial_contrast_pair
#check @Concise.RadialLogReadouts.radial_geodesic_readouts
