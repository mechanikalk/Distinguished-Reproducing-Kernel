import Particles.DepthLaw
import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The existing exponential expression is a calculated readout of the same
noncompact cubic kernel along its explicitly parametrized first-coordinate curve.
There is no mass normalization parameter and no physical mass identification.
The coordinate parameter is r/2 as in DepthLaw; no distance theorem is asserted.
-/
noncomputable section
set_option autoImplicit false
namespace Particles.KernelDepthReadout
open Drk.FPL.KernelJetCarrier

def radialPoint (r : ℝ) : Fin 2 → ℂ := ![(Real.tanh (r / 2) : ℂ), 0]

theorem radial_overlap (r : ℝ) :
    overlap (radialPoint r) (radialPoint r) = ((Real.tanh (r / 2)) ^ 2 : ℝ) := by
  change (∑ i : Fin 2, radialPoint r i * star (radialPoint r i)) = _
  rw [Fin.sum_univ_two]
  change (Real.tanh (r / 2) : ℂ) * star (Real.tanh (r / 2) : ℂ) + 0 * star (0 : ℂ) = _
  simp only [Complex.star_def, Complex.conj_ofReal, zero_mul, add_zero,
    pow_two, Complex.ofReal_mul]

theorem one_sub_tanh_sq (t : ℝ) :
    1 - Real.tanh t ^ 2 = (Real.cosh t ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  have hi := Real.cosh_sq_sub_sinh_sq t
  field_simp
  nlinarith

theorem radial_point_in_ball (r : ℝ) :
    (overlap (radialPoint r) (radialPoint r)).re < 1 := by
  rw [radial_overlap, Complex.ofReal_re]
  have hp : 0 < (Real.cosh (r / 2) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _))
  rw [← one_sub_tanh_sq] at hp
  linarith

/-- Equality to the diagonal of the existing kernel, not an assumed lock law. -/
theorem kernel_diagonal (r : ℝ) :
    kernel false 3 (radialPoint r) (radialPoint r) =
      ((DepthLaw.massWeight r : ℂ) ^ 2) := by
  rw [kernel, radial_overlap, DepthLaw.exponential_depth]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have ht : (1 : ℂ) - (Real.tanh (r / 2) ^ 2 : ℝ) =
      ((Real.cosh (r / 2) : ℂ) ^ 2)⁻¹ := by
    exact_mod_cast one_sub_tanh_sq (r / 2)
  rw [ht, inv_pow, inv_inv]
  push_cast
  ring

theorem readout_positive (r : ℝ) : 0 < DepthLaw.massWeight r :=
  Real.exp_pos _

/-- The nonnegative square root is fixed by the actual diagonal kernel value. -/
theorem readout_eq_kernel_sqrt (r : ℝ) :
    DepthLaw.massWeight r =
      Real.sqrt (kernel false 3 (radialPoint r) (radialPoint r)).re := by
  rw [kernel_diagonal]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  exact (Real.sqrt_sq (le_of_lt (readout_positive r))).symm

/-- The same normalization gives one, not zero, at the origin. -/
theorem origin_readout :
    DepthLaw.massWeight 0 = 1 ∧
      kernel false 3 (radialPoint 0) (radialPoint 0) = 1 := by
  rw [kernel_diagonal, DepthLaw.massWeight_zero]
  norm_num

end Particles.KernelDepthReadout
