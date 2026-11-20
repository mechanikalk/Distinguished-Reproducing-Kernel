import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport

/-!
The normalized off-diagonal kernel modulus is already determined by TWO real
evaluation nullspaces and the maintained Hilbert metric. It is the coefficient
of the triple product of their orthogonal projections. Therefore a real
isometry carrying those two nullspaces preserves it, without a complex-linear
transport law, a normalized origin, a continuous family or all-label covariance.

This is a necessary metric test for the supplied scalar RKHS. Identification
of that SAME kernel and the transported evaluation fibers with the full
reproductive construction remains an explicit construction obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.TwoEvaluationFiberMetric

open KernelEvaluationCommutant EvaluationNullspaceTransport
open scoped InnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • c • v
    exact mul_smul _ _ _

private def projection (x : X) : H →L[ℝ] H :=
  (‖RKHS.kerFun H x 1‖ ^ 2)⁻¹ • (energy x).restrictScalars ℝ

private theorem projection_apply (x : X) (f : H) :
    projection x f = (‖RKHS.kerFun H x 1‖ ^ 2)⁻¹ • energy x f := rfl

/-- The squared normalized overlap of the original kernel sections. -/
-- Review role: SUPPORT | TwoEvaluationFiberMetric.overlap
def overlap (x y : X) : ℝ :=
  Complex.normSq (RKHS.kernel H x y 1) /
    (‖RKHS.kerFun H x 1‖ ^ 2 * ‖RKHS.kerFun H y 1‖ ^ 2)

private theorem kernel_diagonal (x : X) :
    RKHS.kernel H x x 1 = (‖RKHS.kerFun H x 1‖ ^ 2 : ℝ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (RKHS.kerFun H x 1)
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply] at h
  simpa only [RCLike.inner_apply, map_one, mul_one, Complex.ofReal_pow] using h

/-- The coefficient can be calculated using only the two diagonal readings
and their one off-diagonal kernel value. No section normalization is changed. -/
-- Review role: BRIDGE | TwoEvaluationFiberMetric.overlap_eq_kernel
theorem overlap_eq_kernel (x y : X) :
    overlap (H := H) x y = Complex.normSq (RKHS.kernel H x y 1) /
      ((RKHS.kernel H x x 1).re * (RKHS.kernel H y y 1).re) := by
  simp only [overlap, kernel_diagonal, Complex.ofReal_re]

private theorem kernel_reverse (x y : X) :
    RKHS.kernel H y x 1 = star (RKHS.kernel H x y 1) := by
  have h := inner_conj_symm (𝕜 := ℂ) (RKHS.kerFun H y 1) (RKHS.kerFun H x 1)
  simpa only [RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply,
    map_one, mul_one] using h.symm

private theorem energy_triple (x y : X) (f : H) :
    energy x (energy y (energy x f)) =
      Complex.normSq (RKHS.kernel H x y 1) • energy x f := by
  change energy x (energy y (energy x f)) =
    (Complex.normSq (RKHS.kernel H x y 1) : ℂ) • energy x f
  simp only [energy_apply, RKHS.coe_smul, Pi.smul_apply, RKHS.kerFun_apply,
    smul_eq_mul, smul_smul, kernel_reverse x y]
  congr 1
  rw [Complex.normSq_eq_conj_mul_self]
  change f x * star (RKHS.kernel H x y 1) * RKHS.kernel H x y 1 =
    (star (RKHS.kernel H x y 1) * RKHS.kernel H x y 1) * f x
  ring

private theorem projection_triple (x y : X) (f : H) :
    projection x (projection y (projection x f)) =
      overlap (H := H) x y • projection x f := by
  simp only [projection_apply, map_smul, smul_smul]
  rw [energy_triple, smul_smul]
  congr 1
  simp only [overlap, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem projection_transport (U : H ≃ₗᵢ[ℝ] H) (x x' : X)
    (hx : RKHS.kerFun H x 1 ≠ 0) (hx' : RKHS.kerFun H x' 1 ≠ 0)
    (hnull : ∀ f : H, f x = 0 ↔ (U f) x' = 0) (f : H) :
    U (projection x f) = projection x' (U f) := by
  have hd : ‖RKHS.kerFun H x 1‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  simp only [projection_apply, map_smul]
  rw [rkhs_energy_of_fibers U x x' hx hx' hnull, smul_smul]
  congr 1
  field_simp

private theorem projection_section (x : X) (hx : RKHS.kerFun H x 1 ≠ 0) :
    projection x (RKHS.kerFun H x 1) = RKHS.kerFun H x 1 := by
  rw [projection_apply, energy_apply, RKHS.kerFun_apply, kernel_diagonal]
  change (‖RKHS.kerFun H x 1‖ ^ 2)⁻¹ •
    ((‖RKHS.kerFun H x 1‖ ^ 2) • RKHS.kerFun H x 1) = RKHS.kerFun H x 1
  simp [smul_smul, norm_ne_zero_iff.mpr hx]

/-- Only the two specified evaluation fibers are needed. In particular the
transport may be merely real-linear, and arbitrary scalar gauge factors on
sections cannot repair a mismatch of this normalized off-diagonal modulus. -/
-- Review role: MAIN | TwoEvaluationFiberMetric.overlap_of_two_fibers
theorem overlap_of_two_fibers (U : H ≃ₗᵢ[ℝ] H) (x y x' y' : X)
    (hx : RKHS.kerFun H x 1 ≠ 0) (hy : RKHS.kerFun H y 1 ≠ 0)
    (hx' : RKHS.kerFun H x' 1 ≠ 0) (hy' : RKHS.kerFun H y' 1 ≠ 0)
    (hnullx : ∀ f : H, f x = 0 ↔ (U f) x' = 0)
    (hnully : ∀ f : H, f y = 0 ↔ (U f) y' = 0) :
    overlap (H := H) x y = overlap (H := H) x' y' := by
  let k := RKHS.kerFun H x 1
  have h := congrArg U (projection_triple x y k)
  rw [projection_transport U x x' hx hx' hnullx,
    projection_transport U y y' hy hy' hnully,
    projection_transport U x x' hx hx' hnullx,
    projection_triple, map_smul,
    projection_transport U x x' hx hx' hnullx] at h
  have hp : projection x' (U k) = U k := by
    rw [← projection_transport U x x' hx hx' hnullx, projection_section x hx]
  rw [hp] at h
  have hk : U k ≠ 0 := by simpa using U.injective.ne hx
  exact (smul_left_injective ℝ hk) h.symm

end Drk.FPL.TwoEvaluationFiberMetric
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
