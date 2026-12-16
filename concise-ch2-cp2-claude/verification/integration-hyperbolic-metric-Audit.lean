import Lean
import Concise.HyperbolicBallEstimate
set_option maxHeartbeats 0
set_option pp.universes true
open Lean Elab Command
namespace CanonicalHyperbolicAudit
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
  let modules : Array Name := #[`Concise.HyperbolicPositiveCone, `Concise.HyperbolicArcosh, `Concise.HyperbolicTriangle, `Concise.HyperbolicMetric, `Concise.HyperbolicBallEstimate]
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx]!
    unless modules.contains moduleName do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom: {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("module",toJson moduleName.toString), ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")), ("axioms",toJson (axioms.map Name.toString))])
    logInfo m!"Audited {n}"
  IO.FS.writeFile "/private/tmp/CH2HyperbolicCanonical/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} compiled owned declarations audited"
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``Concise.HyperbolicPositiveCone.orthogonal_energy_neg, #[``Concise.HyperbolicPositiveCone.tail_cauchy, ``Concise.HyperbolicPositiveCone.orthogonal_time_bound]),
    (``Concise.HyperbolicPositiveCone.reverse_cauchy, #[``Concise.HyperbolicPositiveCone.orthogonal_energy_nonpos, ``Concise.QuadranceSpread.projected_norm, ``Concise.QuadranceSpread.projection_incident]),
    (``Concise.HyperbolicPositiveCone.realPair_eq_one_iff_proportional, #[``Concise.HyperbolicPositiveCone.orthogonal_energy_eq_zero, ``Concise.HyperbolicPositiveCone.projected_energy]),
    (``Concise.HyperbolicArcosh.two_arcosh_triangle_of_overlap_bound, #[``Real.cosh_add, ``Real.cosh_arcosh, ``Real.sinh_arcosh, ``Real.arcosh_le_arcosh, ``Real.arcosh_cosh]),
    (``Concise.HyperbolicTriangle.orthogonal_cauchy, #[``Concise.HyperbolicPositiveCone.orthogonal_energy_neg, ``Concise.HyperbolicPositiveCone.orthogonal_energy_nonpos, ``Concise.HyperbolicTriangle.projected_energy_nonnull, ``Concise.QuadranceSpread.projected_norm]),
    (``Concise.HyperbolicTriangle.unit_overlap_bound, #[``Concise.HyperbolicTriangle.orthogonal_cauchy, ``Concise.HyperbolicTriangle.unit_mixed_projection, ``norm_add_le, ``Concise.HyperbolicPositiveCone.projected_energy]),
    (``Concise.HyperbolicTriangle.vectorDistance_triangle, #[``Concise.HyperbolicTriangle.normalize_energy, ``Concise.HyperbolicTriangle.realPair_rescaling, ``Concise.HyperbolicTriangle.unit_overlap_bound, ``Concise.HyperbolicArcosh.two_arcosh_triangle_of_overlap_bound]),
    (``Concise.HyperbolicMetric.rayOverlap, #[``Concise.HyperbolicTriangle.realPair_rescaling, ``Quotient.lift₂]),
    (``Concise.HyperbolicMetric.positive_of_mk_eq, #[``Concise.HyperbolicTriangle.positive_smul, ``Projectivization.mk_eq_mk_iff]),
    (``Concise.HyperbolicMetric.positiveMetric, #[``Concise.HyperbolicMetric.distance_triangle, ``Concise.HyperbolicTriangle.vectorDistance_triangle, ``Concise.HyperbolicTriangle.unit_overlap_bound, ``Concise.HyperbolicTriangle.orthogonal_cauchy, ``Concise.HyperbolicMetric.distance_eq_zero, ``Concise.HyperbolicPositiveCone.reverse_cauchy_eq_iff_proportional, ``Projectivization.mk_eq_mk_iff']),
    (``Concise.HyperbolicMetric.metric_affine_cosh_readout, #[``Concise.HyperbolicMetric.positiveMetric, ``Concise.HyperbolicMetric.affinePoint, ``Concise.HyperbolicMetric.affine_cosh_readout, ``Concise.HyperbolicPositiveCone.positive_affineLift_iff, ``Real.cosh_arcosh]),
    (``Concise.HyperbolicBallEstimate.coordinateGap_le_pair_sub_one, #[``Concise.HyperbolicBallEstimate.affine_pair_remainder, ``Concise.HyperbolicPositiveCone.positive_affineLift_iff]),
    (``Concise.HyperbolicBallEstimate.coordinate_norm_le_sinh_distance, #[``Concise.HyperbolicBallEstimate.coordinateGap_le_pair_sub_one, ``Concise.HyperbolicBallEstimate.coordinate_norm_le_sqrt_gap, ``Concise.HyperbolicMetric.affine_cosh_readout, ``Concise.HyperbolicMetric.distance_nonneg])]
  let forbidden : Array Name := #[`Drk.FPL.KernelGeometryCover.MetricFromKernel, `Drk.FPL.KernelGeometryCover.CH2Distance, `Drk.FPL.KernelGeometryCover.CH2MetricReadout, `Concise.CompactAngularDistance.angularDistance_triangle, `Concise.CompactAngularDistance.angularMetric]
  let mut rows : Array Json := #[]
  for (root, required) in checks do
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in forbidden do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),("forbidden",toJson (forbidden.map Name.toString)),("dependency_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2HyperbolicCanonical/routes.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} actual-dependency routes passed"
end CanonicalHyperbolicAudit
#check @Concise.HyperbolicPositiveCone.tailFeature
#check @Concise.HyperbolicPositiveCone.tailPair
#check @Concise.HyperbolicPositiveCone.tailEnergy
#check @Concise.HyperbolicPositiveCone.energy
#check @Concise.HyperbolicPositiveCone.Positive
#check @Concise.HyperbolicPositiveCone.tailPair_eq_inner
#check @Concise.HyperbolicPositiveCone.tailEnergy_eq_norm_sq
#check @Concise.HyperbolicPositiveCone.tailEnergy_nonneg
#check @Concise.HyperbolicPositiveCone.diagonal_eq_energy
#check @Concise.HyperbolicPositiveCone.positive_iff
#check @Concise.HyperbolicPositiveCone.positive_time_ne_zero
#check @Concise.HyperbolicPositiveCone.positive_diagonal_ne_zero
#check @Concise.HyperbolicPositiveCone.tail_cauchy
#check @Concise.HyperbolicPositiveCone.orthogonal_time_bound
#check @Concise.HyperbolicPositiveCone.orthogonal_energy_nonpos
#check @Concise.HyperbolicPositiveCone.orthogonal_energy_eq_zero
#check @Concise.HyperbolicPositiveCone.orthogonal_energy_neg
#check @Concise.HyperbolicPositiveCone.projected_energy
#check @Concise.HyperbolicPositiveCone.reverse_cauchy
#check @Concise.HyperbolicPositiveCone.reverse_cauchy_eq_iff_projected_zero
#check @Concise.HyperbolicPositiveCone.reverse_cauchy_eq_iff_proportional
#check @Concise.HyperbolicPositiveCone.positive_affineLift_iff
#check @Concise.HyperbolicPositiveCone.realPair
#check @Concise.HyperbolicPositiveCone.pairEta_eq_realPair
#check @Concise.HyperbolicPositiveCone.realPair_ge_one
#check @Concise.HyperbolicPositiveCone.realPair_eq_one_iff_proportional
#check @Concise.HyperbolicArcosh.two_arcosh_triangle_of_overlap_bound
#check @Concise.HyperbolicTriangle.positive_nonzero
#check @Concise.HyperbolicTriangle.energy_smul
#check @Concise.HyperbolicTriangle.positive_smul
#check @Concise.HyperbolicTriangle.projected_energy_nonnull
#check @Concise.HyperbolicTriangle.projected_orthogonal
#check @Concise.HyperbolicTriangle.orthogonal_cauchy
#check @Concise.HyperbolicTriangle.unit_mixed_projection
#check @Concise.HyperbolicTriangle.norm_pair_comm
#check @Concise.HyperbolicTriangle.unit_pair_ge_one
#check @Concise.HyperbolicTriangle.unit_overlap_bound
#check @Concise.HyperbolicTriangle.realPair_rescaling
#check @Concise.HyperbolicTriangle.normalize
#check @Concise.HyperbolicTriangle.normalize_energy
#check @Concise.HyperbolicTriangle.normalize_scale_ne_zero
#check @Concise.HyperbolicTriangle.pairArg
#check @Concise.HyperbolicTriangle.unit_pairArg
#check @Concise.HyperbolicTriangle.normalize_pairArg
#check @Concise.HyperbolicTriangle.pairArg_ge_one
#check @Concise.HyperbolicTriangle.vectorDistance
#check @Concise.HyperbolicTriangle.vectorDistance_triangle
#check @Concise.HyperbolicMetric.Ray
#check @Concise.HyperbolicMetric.HasPositiveRepresentative
#check @Concise.HyperbolicMetric.PositiveRay
#check @Concise.HyperbolicMetric.mk
#check @Concise.HyperbolicMetric.exists_rep
#check @Concise.HyperbolicMetric.positive_of_mk_eq
#check @Concise.HyperbolicMetric.rayOverlap
#check @Concise.HyperbolicMetric.rayOverlap_mk
#check @Concise.HyperbolicMetric.distance
#check @Concise.HyperbolicMetric.distance_mk
#check @Concise.HyperbolicMetric.vectorDistance_comm
#check @Concise.HyperbolicMetric.realPair_self
#check @Concise.HyperbolicMetric.vectorDistance_self
#check @Concise.HyperbolicMetric.vectorDistance_zero_proportional
#check @Concise.HyperbolicMetric.distance_nonneg
#check @Concise.HyperbolicMetric.distance_self
#check @Concise.HyperbolicMetric.distance_comm
#check @Concise.HyperbolicMetric.distance_triangle
#check @Concise.HyperbolicMetric.distance_eq_zero
#check @Concise.HyperbolicMetric.positiveMetric
#check @Concise.HyperbolicMetric.overlap_ge_one
#check @Concise.HyperbolicMetric.sqrt_overlap_ge_one
#check @Concise.HyperbolicMetric.cosh_readout
#check @Concise.HyperbolicMetric.affinePoint
#check @Concise.HyperbolicMetric.affinePoint_injective
#check @Concise.HyperbolicMetric.affine_cosh_readout
#check @Concise.HyperbolicMetric.metric_affine_cosh_readout
#check @Concise.HyperbolicBallEstimate.coordinateGap
#check @Concise.HyperbolicBallEstimate.affine_pair_remainder
#check @Concise.HyperbolicBallEstimate.affine_energy_le_one
#check @Concise.HyperbolicBallEstimate.coordinateGap_nonneg
#check @Concise.HyperbolicBallEstimate.coordinateGap_le_pair_sub_one
#check @Concise.HyperbolicBallEstimate.coordinate_norm_le_sqrt_gap
#check @Concise.HyperbolicBallEstimate.coordinate_norm_le_sinh_distance
