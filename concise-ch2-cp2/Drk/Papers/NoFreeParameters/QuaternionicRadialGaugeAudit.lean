import Drk.Papers.NoFreeParameters.QuaternionicCubicPositivity
import Drk.Papers.NoFreeParameters.CanonicalKernelPairMetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Quaternion

/-!
A real radial gauge can give the quaternionic tautological kernel a cubic
diagonal without giving its sections the compact cubic overlap or mixed
metric/phase jet. We calculate the gauge-invariant overlap and the actual
iterated directional derivative of the same kernel.

The pointwise quaternionic cube is compared algebraically and identified
with the maintained compact scalar cubic only on an explicit complex slice.
No positive quaternionic cubic RKHS, global bundle, reproducing integral,
or solution of the full reproductive datum is asserted here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicRadialGaugeAudit

open Quaternion
open scoped BigOperators Quaternion

-- Review role: SUPPORT | QuaternionicRadialGaugeAudit.normalizedOverlap
def normalizedOverlap {X : Type*} (K : X → X → ℍ) (x y : X) : ℝ :=
  normSq (K x y) / ((K x x).re * (K y y).re)

/-- Cancellation is algebraic, for any real gauge nonzero at the two labels;
it does not assume positive or nonzero diagonal readings. -/
-- Review role: MAIN | QuaternionicRadialGaugeAudit.overlap_real_gauge
theorem overlap_real_gauge {X : Type*} (K : X → X → ℍ) (a : X → ℝ)
    (x y : X) (hx : a x ≠ 0) (hy : a y ≠ 0) :
    normalizedOverlap (fun q r => (a q * a r) • K q r) x y =
      normalizedOverlap K x y := by
  simp only [normalizedOverlap, normSq_smul]
  change (a x * a y) ^ 2 * normSq (K x y) /
    ((a x * a x * (K x x).re) * (a y * a y * (K y y).re)) = _
  have hden : (a x * a x * (K x x).re) * (a y * a y * (K y y).re) =
      (a x * a y) ^ 2 * ((K x x).re * (K y y).re) := by ring
  rw [hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hx hy))

-- Review role: SUPPORT | QuaternionicRadialGaugeAudit.radial
def radial (q : ℍ) : ℝ := 1 + normSq q

-- Review role: SUPPORT | QuaternionicRadialGaugeAudit.tautological
def tautological (q r : ℍ) : ℍ := 1 + q * star r

-- Review role: SUPPORT | QuaternionicRadialGaugeAudit.gaugedKernel
def gaugedKernel (q r : ℍ) : ℍ := (radial q * radial r) • tautological q r

-- Review role: SUPPORT | QuaternionicRadialGaugeAudit.radial_pos
theorem radial_pos (q : ℍ) : 0 < radial q := by
  have h := Quaternion.normSq_nonneg (a := q)
  dsimp [radial]
  linarith

-- Review role: SUPPORT | QuaternionicRadialGaugeAudit.tautological_diagonal
theorem tautological_diagonal (q : ℍ) : tautological q q = (radial q : ℍ) := by
  simp [tautological, radial, self_mul_star]

/-- The quaternion-valued diagonal is real and exactly cubic. -/
-- Review role: MAIN | QuaternionicRadialGaugeAudit.diagonal
theorem diagonal (q : ℍ) : gaugedKernel q q = ((radial q ^ 3 : ℝ) : ℍ) := by
  rw [gaugedKernel, tautological_diagonal]
  simp only [Quaternion.smul_coe]
  congr 1
  ring

/-- Positive radial gauges cannot change normalized section overlaps. -/
-- Review role: MAIN | QuaternionicRadialGaugeAudit.overlap_eq_tautological
theorem overlap_eq_tautological (q r : ℍ) :
    normalizedOverlap gaugedKernel q r = normalizedOverlap tautological q r :=
  overlap_real_gauge tautological radial q r (ne_of_gt (radial_pos q))
    (ne_of_gt (radial_pos r))

-- Review role: BRIDGE | QuaternionicRadialGaugeAudit.overlap_formula
theorem overlap_formula (q r : ℍ) :
    normalizedOverlap gaugedKernel q r =
      normSq (1 + q * star r) / (radial q * radial r) := by
  rw [overlap_eq_tautological]
  simp only [normalizedOverlap, tautological_diagonal, Quaternion.re_coe]
  rfl

/-- The actual pointwise cubic raises this normalized overlap to degree three.
Its positivity over the full quaternionic chart is not asserted. -/
-- Review role: BRIDGE | QuaternionicRadialGaugeAudit.cubic_overlap
theorem cubic_overlap (q r : ℍ) :
    normalizedOverlap (QuaternionicCubicPositivity.powerKernel 3) q r =
      (normalizedOverlap gaugedKernel q r) ^ 3 := by
  rw [overlap_formula]
  change normSq (tautological q r ^ 3) /
    ((tautological q q ^ 3).re * (tautological r r ^ 3).re) = _
  simp only [map_pow, tautological_diagonal, ← Quaternion.coe_pow, Quaternion.re_coe]
  simp only [div_pow, mul_pow, tautological]

/-- This is the maintained compact cubic on the first complex coordinate. -/
-- Review role: BRIDGE | QuaternionicRadialGaugeAudit.cubic_complex_slice
theorem cubic_complex_slice (z w : ℂ) :
    QuaternionicCubicPositivity.powerKernel 3
      (QuaternionicPhaseEmbedding.complexScalar z)
      (QuaternionicPhaseEmbedding.complexScalar w) =
    QuaternionicPhaseEmbedding.complexScalar
      (KernelJetCarrier.kernel true 3 (![z, 0] : Fin 2 → ℂ) ![w, 0]) := by
  unfold QuaternionicCubicPositivity.powerKernel
  rw [← QuaternionicPhaseEmbedding.ofComplex_star]
  simp [KernelJetCarrier.kernel, KernelJetCarrier.overlap, Fin.sum_univ_two]

/-- Two independent real scale parameters expose both directional slots. -/
-- Review role: BRIDGE | QuaternionicRadialGaugeAudit.scaled_formula
theorem scaled_formula (u v : ℍ) (s t : ℝ) :
    gaugedKernel (s • u) (t • v) =
      ((1 + s ^ 2 * normSq u) * (1 + t ^ 2 * normSq v)) •
        (1 + (s * t) • (u * star v)) := by
  simp only [gaugedKernel, radial, tautological, normSq_smul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm t s]

/-- The first label derivative retains the radial factor, calculated before
any derivative in the entering coordinate is taken. -/
-- Review role: BRIDGE | QuaternionicRadialGaugeAudit.first_label_derivative
theorem first_label_derivative (u v : ℍ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gaugedKernel (s • u) (t • v))
      ((1 + s ^ 2 * normSq u) • (s • (u * star v))) 0 := by
  have hfactor := (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (normSq v)).const_add 1
  have hlinear := (((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const
    (u * star v)).const_add 1
  have h := (hfactor.const_mul (1 + s ^ 2 * normSq u)).smul hlinear
  convert h using 1
  · funext t
    exact scaled_formula u v s t
  · simp

/-- The mixed quaternion-valued jet is ONE copy of the Hermitian pairing;
its real and imaginary components supply the metric and phase respectively. -/
-- Review role: MAIN | QuaternionicRadialGaugeAudit.mixed_jet
theorem mixed_jet (u v : ℍ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => gaugedKernel (s • u) (t • v)) 0)
      (u * star v) 0 := by
  have hfactor := (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (normSq u)).const_add 1
  have h := hfactor.smul ((hasDerivAt_id (0 : ℝ)).smul_const (u * star v))
  convert h using 1
  · funext s
    exact (first_label_derivative u v s).deriv
  · simp

/-- In contrast the same mixed jet of the pointwise cubic is THREE copies. -/
-- Review role: MAIN | QuaternionicRadialGaugeAudit.cubic_mixed_jet
theorem cubic_mixed_jet (u v : ℍ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      QuaternionicCubicPositivity.powerKernel 3 (s • u) (t • v)) 0)
      ((3 : ℝ) • (u * star v)) 0 := by
  have hfirst (s : ℝ) : HasDerivAt (fun t : ℝ =>
      QuaternionicCubicPositivity.powerKernel 3 (s • u) (t • v))
      ((3 : ℝ) • (s • (u * star v))) 0 := by
    have hlinear := (((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const
      (u * star v)).const_add 1
    have h := (hlinear.mul hlinear).mul hlinear
    convert h using 1
    · funext t
      simp only [QuaternionicCubicPositivity.powerKernel, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ, pow_zero,
        one_mul, id_eq, Pi.mul_apply]
      rw [mul_comm t s]
    · simp only [Pi.mul_apply, id_eq, mul_zero, zero_smul, add_zero, mul_one, one_mul]
      module
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (u * star v)).const_smul (3 : ℝ)
  convert h using 1
  · funext s
    exact (hfirst s).deriv
  · simp

/-- Strictly interior commuting labels already distinguish the gauge from
the cubic normalized overlap, despite their identical diagonal. -/
-- Review role: DIAGNOSTIC | QuaternionicRadialGaugeAudit.interior_overlap_defect
theorem interior_overlap_defect :
    let q : ℍ := ⟨0, 1 / 2, 0, 0⟩
    let r : ℍ := ⟨1 / 2, 0, 0, 0⟩
    normalizedOverlap gaugedKernel q r = (17 / 25 : ℝ) ∧
    normalizedOverlap (QuaternionicCubicPositivity.powerKernel 3) q r =
      (17 / 25 : ℝ) ^ 3 ∧
    normalizedOverlap gaugedKernel q r ≠
      normalizedOverlap (QuaternionicCubicPositivity.powerKernel 3) q r := by
  dsimp only
  rw [cubic_overlap, overlap_formula]
  norm_num [radial, Quaternion.normSq_def']

end Drk.FPL.QuaternionicRadialGaugeAudit
