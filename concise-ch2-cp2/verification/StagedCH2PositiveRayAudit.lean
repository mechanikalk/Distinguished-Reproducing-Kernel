import Lean
import CH2PositiveRayMetric
set_option maxHeartbeats 0
open Lean Elab Command
namespace PositiveRayAudit
def direct (env : Environment) (name : Name) : Array Name :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]

def reachable (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    pending := pending ++ direct env name
  return seen

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[idx]! == `CH2PositiveRayMetric do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom: {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString), ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")), ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2PositiveConeAudit/ray-owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} compiled owned declarations audited"
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``Concise.PositiveRayMetricDraft.rayOverlap, #[``Concise.HyperbolicMetricDraft.realPair_rescaling, ``Quotient.lift₂]),
    (``Concise.PositiveRayMetricDraft.positive_of_mk_eq, #[``Concise.HyperbolicMetricDraft.positive_smul, ``Projectivization.mk_eq_mk_iff]),
    (``Concise.PositiveRayMetricDraft.positiveMetric, #[``Concise.PositiveRayMetricDraft.distance_triangle, ``Concise.HyperbolicMetricDraft.vectorDistance_triangle, ``Concise.HyperbolicMetricDraft.unit_overlap_bound, ``Concise.HyperbolicMetricDraft.orthogonal_cauchy, ``Concise.PositiveRayMetricDraft.distance_eq_zero, ``Concise.PositiveConeDraft.reverse_cauchy_eq_iff_proportional, ``Projectivization.mk_eq_mk_iff']),
    (``Concise.PositiveRayMetricDraft.metric_affine_cosh_readout, #[``Concise.PositiveRayMetricDraft.positiveMetric, ``Concise.PositiveRayMetricDraft.affinePoint, ``Concise.PositiveRayMetricDraft.affine_cosh_readout, ``Concise.PositiveConeDraft.positive_affineLift_iff, ``Real.cosh_arcosh])]
  let mut rows : Array Json := #[]
  for (root, required) in checks do
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in #[`Drk.FPL.KernelGeometryCover.MetricFromKernel, `Drk.FPL.KernelGeometryCover.CH2Distance, `Drk.FPL.KernelGeometryCover.CH2MetricReadout] do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),("dependency_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2PositiveConeAudit/ray-routes.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} actual-dependency routes passed"
end PositiveRayAudit
#check @Concise.PositiveRayMetricDraft.Ray
#check @Concise.PositiveRayMetricDraft.HasPositiveRepresentative
#check @Concise.PositiveRayMetricDraft.PositiveRay
#check @Concise.PositiveRayMetricDraft.mk
#check @Concise.PositiveRayMetricDraft.exists_rep
#check @Concise.PositiveRayMetricDraft.positive_of_mk_eq
#check @Concise.PositiveRayMetricDraft.rayOverlap
#check @Concise.PositiveRayMetricDraft.rayOverlap_mk
#check @Concise.PositiveRayMetricDraft.distance
#check @Concise.PositiveRayMetricDraft.distance_mk
#check @Concise.PositiveRayMetricDraft.vectorDistance_comm
#check @Concise.PositiveRayMetricDraft.realPair_self
#check @Concise.PositiveRayMetricDraft.vectorDistance_self
#check @Concise.PositiveRayMetricDraft.vectorDistance_zero_proportional
#check @Concise.PositiveRayMetricDraft.distance_nonneg
#check @Concise.PositiveRayMetricDraft.distance_self
#check @Concise.PositiveRayMetricDraft.distance_comm
#check @Concise.PositiveRayMetricDraft.distance_triangle
#check @Concise.PositiveRayMetricDraft.distance_eq_zero
#check @Concise.PositiveRayMetricDraft.positiveMetric
#check @Concise.PositiveRayMetricDraft.overlap_ge_one
#check @Concise.PositiveRayMetricDraft.sqrt_overlap_ge_one
#check @Concise.PositiveRayMetricDraft.cosh_readout
#check @Concise.PositiveRayMetricDraft.affinePoint
#check @Concise.PositiveRayMetricDraft.affinePoint_injective
#check @Concise.PositiveRayMetricDraft.affine_cosh_readout
#check @Concise.PositiveRayMetricDraft.metric_affine_cosh_readout
