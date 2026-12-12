import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicAudit
import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpointMeasure

/-!
Coordinate tests against ALL ambient sampling labels for two specified
quaternion-valued cubic kernels. The sample measure is never restricted to
a quaternionic line. Instead the actual products with coordinate probes
factor through one coordinate of each ambient sample, under the SAME measure.

This extends the literal norm-cubic obstruction to every nonempty finite
quaternionic coordinate carrier. For the literal inverse cubic, reproduction
on a closed unit ball forces each coordinate's squared-norm moment to be one;
two coordinates already contradict the total radius bound. The exponent,
kernel formula, point pairing and ball remain explicit candidate data. This
does not identify the kernel of every quaternionic or octonionic realization.
-/

noncomputable section
namespace Drk.FPL.QuaternionicCoordinateRestriction

open Quaternion MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Review role: SUPPORT | QuaternionicCoordinateRestriction.radius
def radius (q : ι → ℍ) : ℝ := ∑ i, normSq (q i)

-- Review role: SUPPORT | QuaternionicCoordinateRestriction.compactKernel
def compactKernel (p q : ι → ℍ) : ℍ :=
  let τ := 1 + ∑ i, p i * star (q i)
  normSq τ • τ

-- Review role: SUPPORT | QuaternionicCoordinateRestriction.inverseKernel
def inverseKernel (p q : ι → ℍ) : ℍ :=
  let τ := 1 - ∑ i, star (q i) * p i
  (normSq τ ^ 2)⁻¹ • star τ

/-- The affine probe is evaluated against the full ambient label. -/
-- Review role: MAIN | QuaternionicCoordinateRestriction.compact_left_probe
theorem compact_left_probe (a : ι) (z : ℍ) (q : ι → ℍ) :
    compactKernel (Pi.single a z) q =
      QuaternionicWeightedCubicAudit.kernel z (q a) := by
  simp [compactKernel, QuaternionicWeightedCubicAudit.kernel, Pi.single_apply]

-- Review role: MAIN | QuaternionicCoordinateRestriction.compact_right_probe
theorem compact_right_probe (a : ι) (z : ℍ) (p : ι → ℍ) :
    compactKernel p (Pi.single a z) =
      QuaternionicWeightedCubicAudit.kernel (p a) z := by
  simp [compactKernel, QuaternionicWeightedCubicAudit.kernel, Pi.single_apply, apply_ite]

-- Review role: MAIN | QuaternionicCoordinateRestriction.inverse_left_probe
theorem inverse_left_probe (a : ι) (z : ℍ) (q : ι → ℍ) :
    inverseKernel (Pi.single a z) q =
      QuaternionicHardyEndpoint.kernel z (q a) := by
  simp [inverseKernel, QuaternionicHardyEndpoint.kernel, Pi.single_apply, apply_ite]

-- Review role: MAIN | QuaternionicCoordinateRestriction.inverse_right_probe
theorem inverse_right_probe (a : ι) (z : ℍ) (p : ι → ℍ) :
    inverseKernel p (Pi.single a z) =
      QuaternionicHardyEndpoint.kernel (p a) z := by
  simp [inverseKernel, QuaternionicHardyEndpoint.kernel, Pi.single_apply, apply_ite]

-- Review role: BRIDGE | QuaternionicCoordinateRestriction.radius_probe
theorem radius_probe (a : ι) (z : ℍ) : radius (Pi.single a z) = normSq z := by
  simp [radius, Pi.single_apply, apply_ite]

omit [DecidableEq ι] in
-- Review role: BRIDGE | QuaternionicCoordinateRestriction.coordinate_le_radius
theorem coordinate_le_radius (a : ι) (q : ι → ℍ) : normSq (q a) ≤ radius q := by
  exact Finset.single_le_sum (fun i _ => Quaternion.normSq_nonneg) (Finset.mem_univ a)

/-- No change of measure or support assumption occurs in this reduction. -/
-- Review role: MAIN | QuaternionicCoordinateRestriction.no_compact_affine_reproduction
theorem no_compact_affine_reproduction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (label : X → ι → ℍ) (a : ι)
    (hInt : ∀ p q, Integrable (fun x =>
      compactKernel p (label x) * compactKernel (label x) q) μ)
    (hrep : ∀ p q, (∫ x,
      compactKernel p (label x) * compactKernel (label x) q ∂μ) = compactKernel p q) :
    False := by
  apply QuaternionicWeightedCubicAudit.no_positive_reproducing_measure μ (fun x => label x a)
  · intro i j
    simpa only [compact_left_probe, compact_right_probe] using
      hInt (Pi.single a (QuaternionicCubicMeasureObstruction.probe i))
        (Pi.single a (QuaternionicCubicMeasureObstruction.probe j))
  · intro i j
    simpa only [compact_left_probe, compact_right_probe, Pi.single_eq_same] using
      hrep (Pi.single a (QuaternionicCubicMeasureObstruction.probe i))
        (Pi.single a (QuaternionicCubicMeasureObstruction.probe j))

section Inverse
variable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (label : X → ι → ℍ)
    (hball : ∀ᵐ x ∂μ, radius (label x) ≤ 1)
    (hInt : ∀ p q, radius p < 1 → radius q < 1 →
      Integrable (fun x => inverseKernel p (label x) * inverseKernel (label x) q) μ)
    (hrep : ∀ p q, radius p < 1 → radius q < 1 →
      (∫ x, inverseKernel p (label x) * inverseKernel (label x) q ∂μ) = inverseKernel p q)
include hball hInt hrep

/-- Every coordinate sees its own radius-one moment under the original
ambient measure. Ambient labels need not belong to the probed line. -/
-- Review role: MAIN | QuaternionicCoordinateRestriction.inverse_coordinate_boundary
theorem inverse_coordinate_boundary (a : ι) :
    Integrable (fun x => normSq (label x a)) μ ∧
      (∫ x, normSq (label x a) ∂μ) = 1 ∧
      (∀ᵐ x ∂μ, normSq (label x a) = 1) := by
  apply QuaternionicHardyEndpointMeasure.reproduction_forces_boundary μ (fun x => label x a)
  · filter_upwards [hball] with x hx
    exact (coordinate_le_radius a (label x)).trans hx
  · intro p q hp hq
    simpa only [inverse_left_probe, inverse_right_probe] using
      hInt (Pi.single a p) (Pi.single a q)
        (by simpa only [radius_probe] using hp) (by simpa only [radius_probe] using hq)
  · intro p q hp hq
    simpa only [inverse_left_probe, inverse_right_probe, Pi.single_eq_same] using
      hrep (Pi.single a p) (Pi.single a q)
        (by simpa only [radius_probe] using hp) (by simpa only [radius_probe] using hq)

/-- The actual total radius moment equals the quaternionic coordinate count. -/
-- Review role: MAIN | QuaternionicCoordinateRestriction.inverse_total_radius_moment
theorem inverse_total_radius_moment :
    Integrable (fun x => radius (label x)) μ ∧
      (∫ x, radius (label x) ∂μ) = (Fintype.card ι : ℝ) := by
  have hc := inverse_coordinate_boundary μ label hball hInt hrep
  constructor
  · exact integrable_finset_sum _ (fun i _ => (hc i).1)
  · rw [show (fun x => radius (label x)) = (fun x => ∑ i, normSq (label x i)) from rfl,
      integral_finset_sum _ (fun i _ => (hc i).1)]
    simp only [(hc _).2.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Closed-ball sampling is impossible for the specified inverse cubic
in quaternionic dimension at least two, including boundary-supported measures. -/
-- Review role: MAIN | QuaternionicCoordinateRestriction.no_inverse_closed_ball_reproduction
theorem no_inverse_closed_ball_reproduction (hcard : 2 ≤ Fintype.card ι) : False := by
  have hex : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := hex
  have h0 : radius (0 : ι → ℍ) < 1 := by simp [radius]
  have hi0 : Integrable (fun _ : X => (1 : ℝ)) μ ∧ (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by
    apply QuaternionicHardyEndpointReproduction.mass_of_origin μ (fun x => label x a)
    · simpa [inverseKernel, QuaternionicHardyEndpoint.kernel] using hInt 0 0 h0 h0
    · simpa [inverseKernel, QuaternionicHardyEndpoint.kernel] using hrep 0 0 h0 h0
  obtain ⟨hIR, hR⟩ := inverse_total_radius_moment μ label hball hInt hrep
  have hle := integral_mono_ae hIR hi0.1 hball
  rw [hR, hi0.2] at hle
  have hcount : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  linarith

end Inverse
end Drk.FPL.QuaternionicCoordinateRestriction
