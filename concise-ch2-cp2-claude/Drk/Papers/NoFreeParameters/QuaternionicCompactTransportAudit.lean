import Drk.Papers.NoFreeParameters.QuaternionicCubicMetricAudit
import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport

/-!
The positive real comparison kernel of `QuaternionicCubicMetricAudit` does
not extend its isotropy covariance to the compact projective geometry. A
real quaternionic-unitary homogeneous rotation gives the chart map
q ↦ (1+2q)/(2−q). Its action changes the normalized overlap of two evaluation
fibers calculated with that kernel's OWN feature Hilbert metric.

The resulting contradiction permits an arbitrary real isometry on the
feature carrier and arbitrary nonzero value-side gauges, since it tests only
evaluation nullspaces. This rules out this particular comparison kernel with
the required compact rotation. It is not a classification of all H/O kernels,
or a claim that diagonal agreement determines a full geometric metric.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCompactTransportAudit

open Quaternion QuaternionicCubicMetricAudit QuaternionicBoundaryObstruction
open scoped RealInnerProductSpace QuaternionAlgebra

/-- Homogeneous vectors for the quaternionic projective line. -/
-- Review role: SUPPORT | QuaternionicCompactTransportAudit.Homogeneous
abbrev Homogeneous := Fin 2 → ℍ

private def rawRotation (v : Homogeneous) : Homogeneous :=
  ![(2 : ℝ) • v 0 - v 1, v 0 + (2 : ℝ) • v 1]

/-- A literal quaternionic-unitary homogeneous matrix, with real coefficients. -/
-- Review role: SUPPORT | QuaternionicCompactTransportAudit.homogeneousRotation
def homogeneousRotation (v : Homogeneous) : Homogeneous :=
  (Real.sqrt 5)⁻¹ • rawRotation v

private theorem raw_gram (v w : Homogeneous) :
    star (rawRotation v 0) * rawRotation w 0 +
        star (rawRotation v 1) * rawRotation w 1 =
      (5 : ℝ) • (star (v 0) * w 0 + star (v 1) * w 1) := by
  simp only [rawRotation, Matrix.cons_val_zero, Matrix.cons_val_one, star_sub,
    star_add, Quaternion.star_smul]
  norm_cast
  noncomm_ring

/-- The FULL quaternionic Hermitian pairing is preserved, not just its real
part or the norms of the selected probes. -/
-- Review role: MAIN | QuaternionicCompactTransportAudit.homogeneous_gram
theorem homogeneous_gram (v w : Homogeneous) :
    star (homogeneousRotation v 0) * homogeneousRotation w 0 +
        star (homogeneousRotation v 1) * homogeneousRotation w 1 =
      star (v 0) * w 0 + star (v 1) * w 1 := by
  have hs : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ * 5 = 1 := by
    have hh : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hn : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
    nlinarith
  simp only [homogeneousRotation, Pi.smul_apply, Quaternion.star_smul,
    real_smul_mul, mul_real_smul, smul_smul, ← smul_add]
  rw [raw_gram, smul_smul, hs, one_smul]

/-- Real homogeneous coefficients commute with every right quaternionic
scalar. Thus the same map respects quaternionic projective lines. -/
-- Review role: BRIDGE | QuaternionicCompactTransportAudit.homogeneous_right_linear
theorem homogeneous_right_linear (v : Homogeneous) (a : ℍ) :
    homogeneousRotation (fun i => v i * a) =
      fun i => homogeneousRotation v i * a := by
  funext i
  fin_cases i <;>
    simp [homogeneousRotation, rawRotation, add_mul, sub_mul]

/-- The affine chart action of this same homogeneous rotation. Division is
on the right, consistent with the homogeneous right projective line. -/
-- Review role: SUPPORT | QuaternionicCompactTransportAudit.chartRotation
def chartRotation (q : ℍ) : ℍ := (1 + (2 : ℝ) • q) / (2 - q)

private theorem real_smul_div_cancel (c : ℝ) (hc : c ≠ 0) (a b : ℍ) :
    (c • a) / (c • b) = a / b := by
  have hc' : (c : ℍ) ≠ 0 := by
    intro h
    have hh := congrArg (fun z : ℍ => z.re) h
    exact hc hh
  simp only [← Quaternion.coe_mul_eq_smul, div_eq_mul_inv, mul_inv_rev]
  calc
    ((c : ℍ) * a) * (b⁻¹ * (c : ℍ)⁻¹) =
        ((c : ℍ) * (a * b⁻¹)) * (c : ℍ)⁻¹ := by simp only [mul_assoc]
    _ = (a * b⁻¹) * ((c : ℍ) * (c : ℍ)⁻¹) := by
      rw [(Quaternion.coe_commute c (a * b⁻¹)).eq, mul_assoc]
    _ = a * b⁻¹ := by rw [mul_inv_cancel₀ hc', mul_one]

/-- Removing a common nonzero real homogeneous normalization gives exactly
the declared fractional chart action. -/
-- Review role: BRIDGE | QuaternionicCompactTransportAudit.affine_rotation
theorem affine_rotation (q : ℍ) :
    homogeneousRotation ![1, q] 1 / homogeneousRotation ![1, q] 0 = chartRotation q := by
  have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp only [homogeneousRotation, Pi.smul_apply, rawRotation, Matrix.cons_val_zero,
    Matrix.cons_val_one, chartRotation]
  rw [real_smul_div_cancel _ (inv_ne_zero hs)]
  have h2 : (2 : ℝ) • (1 : ℍ) = 2 := by apply Quaternion.ext <;> norm_num
  rw [h2]

-- Review role: SUPPORT | QuaternionicCompactTransportAudit.secondProbe
def secondProbe : ℍ := ⟨0, 1 / 2, 0, 0⟩
-- Review role: SUPPORT | QuaternionicCompactTransportAudit.firstMoved
def firstMoved : ℍ := ⟨1 / 2, 0, 0, 0⟩
-- Review role: SUPPORT | QuaternionicCompactTransportAudit.secondMoved
def secondMoved : ℍ := ⟨6 / 17, 10 / 17, 0, 0⟩

/-- All evaluated chart denominators are nonzero, and the homogeneous
rotation produces precisely these two target labels. -/
-- Review role: MAIN | QuaternionicCompactTransportAudit.probe_rotation
theorem probe_rotation :
    chartRotation 0 = firstMoved ∧ chartRotation secondProbe = secondMoved ∧
    (2 - (0 : ℍ)) ≠ 0 ∧ 2 - secondProbe ≠ 0 := by
  constructor
  · apply Quaternion.ext <;>
      norm_num [chartRotation, firstMoved, div_eq_mul_inv, Quaternion.inv_def, Quaternion.normSq_def']
  constructor
  · apply Quaternion.ext <;>
      norm_num [chartRotation, secondProbe, secondMoved, div_eq_mul_inv, Quaternion.inv_def,
        Quaternion.normSq_def']
  constructor
  · intro h
    have hh := congrArg (fun z : ℍ => z.re) h
    norm_num at hh
  · intro h
    have hh := congrArg QuaternionAlgebra.re h
    norm_num [secondProbe] at hh

/-- The squared overlap of the SAME real evaluation vectors. -/
-- Review role: SUPPORT | QuaternionicCompactTransportAudit.overlap
def overlap (q r : ℍ) : ℝ := kernel q r ^ 2 / (kernel q q * kernel r r)

/-- The compact action fails the normalized metric test even though the
comparison kernel had the exact compact cubic diagonal. -/
-- Review role: MAIN | QuaternionicCompactTransportAudit.overlap_readings
theorem overlap_readings :
    overlap 0 secondProbe = 64 / 125 ∧
    overlap firstMoved secondMoved = 30976 / 53125 := by
  norm_num [overlap, kernel, secondProbe, firstMoved, secondMoved,
    Quaternion.normSq_def']

private def energy (q : ℍ) : Carrier →L[ℝ] Carrier :=
  ReproductiveAdjointCovariance.gram (evaluation q)

private theorem energy_apply (q : ℍ) (v : Carrier) :
    energy q v = (evaluation q).adjoint (evaluation q v) := rfl

private def projection (q : ℍ) : Carrier →L[ℝ] Carrier :=
  (kernel q q)⁻¹ • ReproductiveAdjointCovariance.gram (evaluation q)

private theorem projection_apply (q : ℍ) (v : Carrier) :
    projection q v = (kernel q q)⁻¹ • energy q v := rfl

private theorem diagonal_ne_zero (q : ℍ) : kernel q q ≠ 0 := by
  rw [diagonal]
  have h : 0 ≤ normSq q := Quaternion.normSq_nonneg
  positivity

private theorem coisometry (q : ℍ) :
    (evaluation q).comp (evaluation q).adjoint =
      kernel q q • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro a
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] using evaluation_contraction q q a

private theorem kernel_symm (q r : ℍ) : kernel q r = kernel r q := by
  rw [← feature_gram, ← feature_gram]
  exact real_inner_comm _ _

private theorem energy_triple (q r : ℍ) (v : Carrier) :
    energy q (energy r (energy q v)) = kernel q r ^ 2 • energy q v := by
  simp only [energy_apply, evaluation_contraction]
  rw [kernel_symm r q, ← mul_assoc, ← pow_two]
  exact map_smul (evaluation q).adjoint (kernel q r ^ 2) (evaluation q v)

private theorem projection_triple (q r : ℍ) (v : Carrier) :
    projection q (projection r (projection q v)) = overlap q r • projection q v := by
  simp only [projection_apply, map_smul, smul_smul]
  rw [energy_triple, smul_smul]
  congr 1
  simp only [overlap, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem projection_transport (U : Carrier ≃ₗᵢ[ℝ] Carrier) (q r : ℍ)
    (hnull : ∀ v, evaluation q v = 0 ↔ evaluation r (U v) = 0) (v : Carrier) :
    U (projection q v) = projection r (U v) := by
  have hh := EvaluationNullspaceTransport.energy_transport_of_nullspace
    (evaluation q) (evaluation r) U (kernel q q) (kernel r r)
    (diagonal_ne_zero q) (diagonal_ne_zero r) (coisometry q) (coisometry r) hnull v
  change U ((kernel q q)⁻¹ • ReproductiveAdjointCovariance.gram (evaluation q) v) =
    (kernel r r)⁻¹ • ReproductiveAdjointCovariance.gram (evaluation r) (U v)
  rw [map_smul, hh, smul_smul]
  congr 1
  field_simp [diagonal_ne_zero]

private theorem projection_feature (q : ℍ) : projection q (feature q) = feature q := by
  rw [projection_apply]
  change (kernel q q)⁻¹ • ((innerSL ℝ (feature q)).adjoint
    (inner ℝ (feature q) (feature q))) = feature q
  rw [ContinuousLinearMap.adjoint_innerSL_apply, feature_gram,
    ContinuousLinearMap.toSpanSingleton_apply, smul_smul,
    inv_mul_cancel₀ (diagonal_ne_zero q), one_smul]

private theorem feature_ne_zero (q : ℍ) : feature q ≠ 0 := by
  intro h
  have hh := congrArg (fun v : Carrier => v 0) h
  change (1 : ℍ) = 0 at hh
  exact one_ne_zero hh

/-- The SAME real Hilbert transport cannot carry these two compactly rotated
evaluation nullspaces. Arbitrary nonzero scalar weights do not change those
nullspaces and therefore cannot repair the contradiction. -/
-- Review role: MAIN | QuaternionicCompactTransportAudit.no_real_isometric_two_fiber_transport
theorem no_real_isometric_two_fiber_transport (U : Carrier ≃ₗᵢ[ℝ] Carrier)
    (hfirst : ∀ v, evaluation 0 v = 0 ↔ evaluation firstMoved (U v) = 0)
    (hsecond : ∀ v, evaluation secondProbe v = 0 ↔ evaluation secondMoved (U v) = 0) :
    False := by
  have h := congrArg U (projection_triple 0 secondProbe (feature 0))
  rw [projection_transport U 0 firstMoved hfirst,
    projection_transport U secondProbe secondMoved hsecond,
    projection_transport U 0 firstMoved hfirst,
    projection_triple, map_smul,
    projection_transport U 0 firstMoved hfirst] at h
  have hp : projection firstMoved (U (feature 0)) = U (feature 0) := by
    rw [← projection_transport U 0 firstMoved hfirst, projection_feature]
  rw [hp] at h
  have heq := (smul_left_injective ℝ (by simpa using U.injective.ne (feature_ne_zero 0))) h
  rw [overlap_readings.1, overlap_readings.2] at heq
  norm_num at heq

end Drk.FPL.QuaternionicCompactTransportAudit
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
