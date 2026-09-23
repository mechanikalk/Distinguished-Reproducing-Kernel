import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Elementary checks for radial-section-action.md.
The Fourier integral is evaluated directly. These lemmas do not assert the
full C2 Fubini reduction or the hypergeometric/Gamma integral identities. -/

namespace DRKRadialSection

noncomputable def angularModeAverage (m : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))

theorem angularModeAverage_zero : angularModeAverage 0 = 1 := by
  norm_num [angularModeAverage]

theorem angularModeAverage_nonzero {m : ℕ} (hm : m ≠ 0) :
    angularModeAverage m = 0 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (m : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 :=
    mul_ne_zero hmC (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  unfold angularModeAverage
  rw [integral_exp_mul_complex hc]
  simp [Complex.exp_nat_mul_two_pi_mul_I]

theorem compact_four_phase_average (q : ℂ) :
    ((1 + q) ^ 3 + (1 - q) ^ 3 +
      (1 + Complex.I * q) ^ 3 + (1 - Complex.I * q) ^ 3) / 4 = 1 := by
  calc
    _ = 1 + (3 / 2 : ℂ) * q ^ 2 * (1 + Complex.I ^ 2) := by ring
    _ = 1 := by simp [Complex.I_sq]

theorem casimir_product_factorization (s : ℂ) :
    (1 + 2 * s) * (2 + 2 * s) * (3 + 2 * s) *
      (3 - 2 * s) * (4 - 2 * s) * (5 - 2 * s) =
    (3 - 4 * s * (s - 1)) * (8 - 4 * s * (s - 1)) *
      (15 - 4 * s * (s - 1)) := by
  ring

theorem radial_first_moment :
    (∫ x in (0 : ℝ)..1, 2 * x ^ 2) = 2 / 3 := by
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

theorem compact_overlap_mass_partition (y : ℝ) :
    (1 - y) ^ 3 + 3 * y * (1 - y) ^ 2 +
      3 * y ^ 2 * (1 - y) + y ^ 3 = 1 := by
  ring

end DRKRadialSection

#print axioms DRKRadialSection.angularModeAverage_zero
#print axioms DRKRadialSection.angularModeAverage_nonzero
#print axioms DRKRadialSection.compact_four_phase_average
#print axioms DRKRadialSection.casimir_product_factorization
#print axioms DRKRadialSection.radial_first_moment
#print axioms DRKRadialSection.compact_overlap_mass_partition
