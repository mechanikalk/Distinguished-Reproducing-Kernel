import Lean
import Concise.KernelModulus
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
  if #[`Concise.LogarithmDomain,`Concise.KernelModulus].contains env.header.moduleNames[idx]! then names := names.push n
 unless names.size == 30 do throwError "Incomplete census"
 let graph := buildGraph env names
 let memo := collectAll graph
 for n in graph.names do
  if n.toString.contains "MetricFromKernel" || n.toString.contains "CH2Distance" then
   throwError "Forbidden assumed metric supplier {n}"
 let mut rows : Array Json := #[]
 for n in names do
  let some idx := env.getModuleIdxFor? n | throwError "Missing owner {n}"
  let owner := env.header.moduleNames[idx]!
  let axs := (← collectAxioms n).qsort Name.lt
  unless axs == sorted memo n do throwError "Builtin/memo mismatch {n}"
  for ax in axs do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {n}:{ax}"
  rows := rows.push (Json.mkObj [("name",toJson n.toString),("module",toJson owner.toString),("kind",toJson (direct env n).kind),("axioms",toJson (axs.map Name.toString))])
 IO.FS.writeFile "/private/tmp/CH2KernelModulusIntegration/owned-axioms.json" (Json.arr rows).pretty
 let specs : Array (Name × Array Name × Array Name) := #[
 (`Concise.LogarithmDomain.pairModulus_eq_actual,#[`Concise.LogarithmDomain.pairModulus,`Concise.SignedMetricReadout.affineModulus,`Concise.AffineStabilizerMoment.signedDenominator_eq_real],#[]),
 (`Concise.LogarithmDomain.ordinary_log_domains_iff,#[`Concise.LogarithmDomain.overlap_log_domain_iff,`Concise.LogarithmDomain.pair_log_domain_iff,`Concise.RadialLogReadouts.normalizer_valid,`Concise.RadialLogReadouts.rawKernel_signed],#[]),
 (`Concise.LogarithmDomain.compact_missing_log_guard,#[`Concise.LogarithmDomain.compact_pair_values,`Concise.LogarithmDomain.compact_kernel_values,`Concise.RadialLogReadouts.rawKernel_signed,`Drk.FPL.KernelJetCarrier.kernel,`Concise.RadialLogReadouts.normalizedOverlap,`Concise.SignedMetricReadout.affineModulus],#[`Real.log_zero,`Real.log_zero]),
 (`Concise.LogarithmDomain.compact_normalizer_value,#[`Concise.LogarithmDomain.compact_kernel_values,`Concise.RadialLogReadouts.rawKernel],#[]),
 (`Concise.LogarithmDomain.compact_points_distinct,#[`Concise.SignedMetricReadout.compactPoint_injective,`Concise.SignedMetricReadout.compactPoint],#[]),
 (`Concise.LogarithmDomain.noncompact_log_domains,#[`Concise.LogarithmDomain.ordinary_log_domains_iff,`Concise.SignedMetricReadout.noncompact_metric_readout,`Concise.HyperbolicMetric.cosh_readout],#[]),
 (`Concise.KernelModulus.overlap_norm_sq,#[`Concise.RadialLogReadouts.rawKernel_signed,`Concise.RadialLogReadouts.rawKernel_diagonal,`Concise.RadialLogReadouts.diagonal_positive,`Drk.FPL.KernelJetCarrier.kernel,`Real.sq_sqrt],#[`Concise.RadialLogReadouts.radial_contrast_pair,`Concise.RadialLogReadouts.radial_geodesic_readouts,`Concise.RadialLogReadouts.compact_log_readout,`Concise.RadialLogReadouts.noncompact_log_readout]),
 (`Concise.KernelModulus.source_modulus_pair,#[`Concise.KernelModulus.overlap_modulus,`Concise.KernelModulus.overlap_norm_sq,`Concise.RadialLogReadouts.rawKernel_signed,`Drk.FPL.KernelJetCarrier.kernel],#[`Concise.RadialLogReadouts.radial_contrast_pair,`Concise.RadialLogReadouts.radial_geodesic_readouts,`Concise.RadialLogReadouts.compact_log_readout,`Concise.RadialLogReadouts.noncompact_log_readout]),
 (`Concise.KernelModulus.guarded_logarithm,#[`Concise.KernelModulus.overlap_modulus,`Concise.LogarithmDomain.pair_log_domain_iff,`Real.log_rpow],#[`Concise.RadialLogReadouts.radial_contrast_pair,`Concise.RadialLogReadouts.radial_geodesic_readouts,`Concise.RadialLogReadouts.compact_log_readout,`Concise.RadialLogReadouts.noncompact_log_readout]),
 (`Concise.KernelModulus.source_guarded_log_pair,#[`Concise.KernelModulus.guarded_logarithm,`Concise.LogarithmDomain.noncompact_denominator_nonzero,`Concise.SignedMetricReadout.noncompact_metric_readout],#[`Concise.RadialLogReadouts.radial_contrast_pair,`Concise.RadialLogReadouts.radial_geodesic_readouts,`Concise.RadialLogReadouts.compact_log_readout,`Concise.RadialLogReadouts.noncompact_log_readout])]
 let mut routeRows : Array Json := #[]
 for (root,required,forbidden) in specs do
  let g := buildGraph env #[root]
  for n in forbidden do
   unless !(g.names.contains n) do throwError "Forbidden route {root}->{n}"
  let mut paths : Array Json := #[]
  for n in required do
   let p := pathTo g root n
   unless !p.isEmpty do throwError "Missing route {root}->{n}"
   paths := paths.push (Json.mkObj [("target",toJson n.toString),("path",toJson (p.map Name.toString))])
  routeRows := routeRows.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths),("forbidden_absent",toJson (forbidden.map Name.toString)),("passed",toJson true)])
 IO.FS.writeFile "/private/tmp/CH2KernelModulusIntegration/routes.json" (Json.arr routeRows).pretty
 logInfo m!"All {names.size} owned declarations standard-three-only; builtin/memo exact; {routeRows.size} routes passed"
set_option pp.universes true
#check @Concise.LogarithmDomain.overlap_log_domain_iff
#check @Concise.LogarithmDomain.pairModulus
#check @Concise.LogarithmDomain.pairModulus_eq_actual
#check @Concise.LogarithmDomain.pair_log_domain_iff
#check @Concise.LogarithmDomain.ordinary_log_domains_iff
#check @Concise.LogarithmDomain.left
#check @Concise.LogarithmDomain.right
#check @Concise.LogarithmDomain.left_physical
#check @Concise.LogarithmDomain.right_physical
#check @Concise.LogarithmDomain.compact_pair_values
#check @Concise.LogarithmDomain.compact_pair_orthogonal
#check @Concise.LogarithmDomain.compact_kernel_values
#check @Concise.LogarithmDomain.compact_normalizer_value
#check @Concise.LogarithmDomain.compact_points_distinct
#check @Concise.LogarithmDomain.compact_zero_overlap
#check @Concise.LogarithmDomain.compact_zero_pair_modulus
#check @Concise.LogarithmDomain.compact_zero_pair_real
#check @Concise.LogarithmDomain.compact_missing_log_guard
#check @Concise.LogarithmDomain.noncompact_denominator_nonzero
#check @Concise.LogarithmDomain.noncompact_log_domains
#check @Concise.KernelModulus.overlap_norm_sq
#check @Concise.KernelModulus.pairModulus_nonneg
#check @Concise.KernelModulus.overlap_modulus
#check @Concise.KernelModulus.guarded_logarithm
#check @Concise.KernelModulus.source_modulus_pair
#check @Concise.KernelModulus.source_guarded_log_pair
