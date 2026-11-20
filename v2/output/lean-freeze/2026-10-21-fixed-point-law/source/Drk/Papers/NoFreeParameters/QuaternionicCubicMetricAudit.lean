import Drk.Papers.NoFreeParameters.QuaternionicEvaluationPair
import Drk.Papers.NoFreeParameters.QuaternionicCubicPositivity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
A positive real comparison kernel with the cubic diagonal and full unit
quaternion right-action symmetry. Its four quaternion feature blocks carry
the standard real sum inner product; the first and third blocks are real.
Evaluation and its adjoint produce the calculated real kernel in this same
metric. Its real first variation agrees with the real part of the literal
compact cubic, but its scalar values already differ on a commuting complex
line. The full complex phase jet is not asserted to agree.

This is a component diagnostic, not a solution of the full reproductive
datum or a replacement of its maintained kernel. It identifies why diagonal
agreement, real adjointness, and these isotropies alone do not calculate the
missing compact-line readout law.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCubicMetricAudit

open Quaternion
open scoped InnerProductSpace BigOperators Topology

/-- Four blocks with the real sum inner product, not a maximum product norm. -/
-- Review role: SUPPORT | QuaternionicCubicMetricAudit.Carrier
abbrev Carrier := PiLp 2 (fun _ : Fin 4 => ℍ)

-- Review role: SUPPORT | QuaternionicCubicMetricAudit.feature
def feature (q : ℍ) : Carrier := WithLp.toLp 2
  ![1, Real.sqrt 3 • q, ((Real.sqrt 3 * normSq q : ℝ) : ℍ), normSq q • q]

/-- The real part of 1+3 q r*+3 N(q)N(r)+N(q)N(r) q r*. -/
-- Review role: SUPPORT | QuaternionicCubicMetricAudit.kernel
def kernel (q r : ℍ) : ℝ :=
  1 + 3 * (q * star r).re + 3 * normSq q * normSq r +
    normSq q * normSq r * (q * star r).re

/-- Scalar evaluation in the same feature Hilbert space. -/
-- Review role: SUPPORT | QuaternionicCubicMetricAudit.evaluation
def evaluation (q : ℍ) : Carrier →L[ℝ] ℝ := innerSL ℝ (feature q)

/-- Positivity comes from the explicitly calculated feature Gram. -/
-- Review role: MAIN | QuaternionicCubicMetricAudit.feature_gram
theorem feature_gram (q r : ℍ) : ⟪feature q, feature r⟫_ℝ = kernel q r := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [PiLp.inner_apply]
  simp only [feature, kernel, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Quaternion.inner_def]
  simp
  linear_combination
    (q.re * r.re + q.imI * r.imI + q.imJ * r.imJ + q.imK * r.imK +
      normSq q * normSq r) * hs

/-- Evaluation composed with its actual adjoint gives this scalar kernel. -/
-- Review role: BRIDGE | QuaternionicCubicMetricAudit.evaluation_contraction
theorem evaluation_contraction (q r : ℍ) (a : ℝ) :
    evaluation q ((evaluation r).adjoint a) = kernel q r * a := by
  rw [evaluation, evaluation, ContinuousLinearMap.adjoint_innerSL_apply]
  change ⟪feature q, a • feature r⟫_ℝ = kernel q r * a
  rw [inner_smul_right, feature_gram]
  ring

-- Review role: MAIN | QuaternionicCubicMetricAudit.finite_gram_nonnegative
theorem finite_gram_nonnegative {ι : Type*} [Fintype ι] (q : ι → ℍ) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * kernel (q i) (q j) := by
  have h := real_inner_self_nonneg (x := ∑ i, c i • feature (q i))
  rw [sum_inner] at h
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
    feature_gram, ← mul_assoc] at h
  exact h

/-- The diagonal is exactly the cubic one on every quaternionic label. -/
-- Review role: MAIN | QuaternionicCubicMetricAudit.diagonal
theorem diagonal (q : ℍ) : kernel q q = (1 + normSq q) ^ 3 := by
  rw [kernel, self_mul_star]
  simp
  ring

/-- Full unit right action preserves the same scalar kernel, with no selected
complex slice or unit circle in the symmetry hypothesis. -/
-- Review role: MAIN | QuaternionicCubicMetricAudit.right_unit_covariance
theorem right_unit_covariance (b : ℍ) (hb : normSq b = 1) (q r : ℍ) :
    kernel (q * star b) (r * star b) = kernel q r := by
  have hunit : star b * b = 1 := by rw [star_mul_self, hb, coe_one]
  have hpair : q * star b * star (r * star b) = q * star r := by
    simp only [star_mul, star_star]
    calc
      q * star b * (b * star r) = q * (star b * b) * star r := by simp [mul_assoc]
      _ = q * star r := by rw [hunit, mul_one]
  simp only [kernel, hpair, map_mul, normSq_star, hb, mul_one]

/-- This covariance is for the existing boundary horizontal action. -/
-- Review role: BRIDGE | QuaternionicCubicMetricAudit.horizontalAction_covariance
theorem horizontalAction_covariance (b : ℍ) (hb : normSq b = 1) (q r : ℍ) :
    kernel
      (QuaternionicBoundaryObstruction.horizontalAction 1 b hb (fun _ => q) 0)
      (QuaternionicBoundaryObstruction.horizontalAction 1 b hb (fun _ => r) 0) =
        kernel q r := right_unit_covariance b hb q r

/-- Exact radial polynomial; the first term sees the same real pairing. -/
-- Review role: BRIDGE | QuaternionicCubicMetricAudit.radial_polynomial
theorem radial_polynomial (q r : ℍ) (t : ℝ) :
    kernel (t • q) r =
      1 + 3 * (q * star r).re * t + 3 * normSq q * normSq r * t ^ 2 +
        normSq q * normSq r * (q * star r).re * t ^ 3 := by
  simp [kernel, Quaternion.normSq_def']
  ring

/-- This first variation is a REAL scalar jet, not the compact kernel's
complex phase derivative. -/
-- Review role: MAIN | QuaternionicCubicMetricAudit.first_real_jet
theorem first_real_jet (q r : ℍ) :
    HasDerivAt (fun t : ℝ => kernel (t • q) r) (3 * (q * star r).re) 0 := by
  have h₁ := (hasDerivAt_id (0 : ℝ)).const_mul (3 * (q * star r).re)
  have h₂ := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3 * normSq q * normSq r)
  have h₃ := ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul
    (normSq q * normSq r * (q * star r).re)
  convert ((h₁.const_add 1).add h₂).add h₃ using 1
  · funext t
    exact radial_polynomial q r t
  · norm_num

/-- The maintained cubic-line law is a separate constraint: even its REAL
part differs at two commuting, strictly interior labels. -/
-- Review role: DIAGNOSTIC | QuaternionicCubicMetricAudit.commuting_line_defect
theorem commuting_line_defect :
    let q : ℍ := ⟨1 / 2, 0, 0, 0⟩
    let r : ℍ := ⟨0, 1 / 2, 0, 0⟩
    kernel q r - (QuaternionicCubicPositivity.powerKernel 3 q r).re = (3 / 8 : ℝ) := by
  norm_num [kernel, QuaternionicCubicPositivity.powerKernel, Quaternion.normSq_def',
    pow_succ, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

end Drk.FPL.QuaternionicCubicMetricAudit
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
