import AlgebraicClosure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Archived test of a different weighted integral, not the current DRK
reproducing measure. Not imported by the active proof. Its interpretation
as a DRK reproduction defect is withdrawn; see ExactKernelReproduction.lean. -/

namespace CompactDualSpectrum

noncomputable def closureWeight (x : ℝ) : ℝ := x / (1 - x) ^ 3

noncomputable def closurePrimitive (x : ℝ) : ℝ := x ^ 2 / (2 * (1 - x) ^ 2)

noncomputable def closureMass (eps : ℝ) : ℝ := (1 - eps) ^ 2 / (2 * eps ^ 2)

theorem closurePrimitive_derivative {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt closurePrimitive (closureWeight x) x := by
  have h := ((hasDerivAt_id x).pow 2).div
    ((((hasDerivAt_id x).const_sub 1).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))
  convert h using 1
  dsimp [closurePrimitive, closureWeight]
  field_simp
  ring

/-- This is an actual interval integral, not a definition of its value. -/
theorem closure_cutoff_mass {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    (∫ x in (0 : ℝ)..(1 - eps), closureWeight x) = closureMass eps := by
  have hden : ∀ x ∈ Set.uIcc (0 : ℝ) (1 - eps), 1 - x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    linarith [hx.2]
  have hc : ContinuousOn closureWeight (Set.uIcc (0 : ℝ) (1 - eps)) :=
    continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 3)
      (fun x hx => pow_ne_zero 3 (hden x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => closurePrimitive_derivative (hden x hx)) hc.intervalIntegrable]
  simp [closurePrimitive, closureMass]

theorem closureMass_pos {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    0 < closureMass eps := by
  exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by norm_num) (sq_pos_of_pos heps))

theorem closure_flux_derivative {x : ℂ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun z : ℂ => z ^ 2 / (1 - z))
      (x * (2 - x) / (1 - x) ^ 2) x := by
  have h := ((hasDerivAt_id x).pow 2).div ((hasDerivAt_id x).const_sub 1) hx
  dsimp at h
  convert h using 1
  field_simp
  ring

/-- The exact divergence-form two-jet identity: w*C(F) = (p*F')'. -/
theorem closure_weighted_radial_jet {x : ℂ} (hx : 1 - x ≠ 0) (d1 d2 : ℂ) :
    x / (1 - x) ^ 3 * radialCasimirJet (-1) x d1 d2 =
      x ^ 2 / (1 - x) * d2 + x * (2 - x) / (1 - x) ^ 2 * d1 := by
  dsimp [radialCasimirJet]
  simp only [neg_neg, one_mul, neg_one_mul]
  field_simp
  ring

/-- Algebraic normalization after the Green identity has been established. -/
theorem closure_normalized_flux {eps lam : ℂ} (heps : eps ≠ 0)
    (heps1 : 1 - eps ≠ 0) (hlam : lam ≠ 0) (d1 : ℂ) :
    (((1 - eps) ^ 2 / eps * d1) / lam) /
      ((1 - eps) ^ 2 / (2 * eps ^ 2)) = 2 * eps / lam * d1 := by
  field_simp

noncomputable def closureKernelCoefficient (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * (m + 2) / 2

noncomputable def closureReturnCoefficient (m : ℕ) : ℝ :=
  closureKernelCoefficient m ^ 2 / ((m : ℝ) + 1)

theorem closure_return_multiplier (m : ℕ) :
    closureReturnCoefficient m = closureKernelCoefficient m * (((m : ℝ) + 2) / 2) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  dsimp [closureReturnCoefficient, closureKernelCoefficient]
  field_simp

theorem closure_inverse_multiplier (m : ℕ) :
    (2 / ((m : ℝ) + 2)) * closureReturnCoefficient m = closureKernelCoefficient m := by
  have hm : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [closure_return_multiplier]
  field_simp

/-- The origin and first-degree coefficient already preclude one scalar correction. -/
theorem closure_no_single_scalar :
    ¬ ∃ c : ℝ, c * closureReturnCoefficient 0 = closureKernelCoefficient 0 ∧
      c * closureReturnCoefficient 1 = closureKernelCoefficient 1 := by
  norm_num [closureReturnCoefficient, closureKernelCoefficient]

theorem closure_kernel_euler_identity {u : ℂ} (hu : 1 - u ≠ 0) :
    ((u * (3 / (1 - u) ^ 4) + 2 * (1 / (1 - u) ^ 3)) / 2) =
      (1 + u / 2) / (1 - u) ^ 4 := by
  field_simp
  ring

theorem closure_kernel_shape_difference {u : ℂ} (hu : 1 - u ≠ 0) :
    (1 + u / 2) / (1 - u) ^ 4 - 1 / (1 - u) ^ 3 =
      (3 * u / 2) / (1 - u) ^ 4 := by
  field_simp
  ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.closure_cutoff_mass
#print axioms CompactDualSpectrum.closure_weighted_radial_jet
#print axioms CompactDualSpectrum.closure_normalized_flux
#print axioms CompactDualSpectrum.closure_inverse_multiplier
#print axioms CompactDualSpectrum.closure_no_single_scalar
#print axioms CompactDualSpectrum.closure_kernel_euler_identity
