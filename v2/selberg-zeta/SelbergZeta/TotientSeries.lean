import SelbergZeta.ModularScattering
import Mathlib.Data.Nat.Totient

/-!
The arithmetic Dirichlet-series evaluation needed for the modular Eisenstein
constant term. This uses the elementary divisor sum for Euler's totient and
absolute Dirichlet convolution, with convergence proved for Re(s)>2.
It does not assert a Hecke trace evaluation or a class-number formula.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped ArithmeticFunction.zeta

namespace SelbergZeta

def totientArithmetic : ArithmeticFunction ℂ where
  toFun n := (n.totient : ℂ)
  map_zero' := by simp

theorem totientArithmetic_mul_zeta :
    totientArithmetic * (ζ : ArithmeticFunction ℂ) =
      ⟨fun n ↦ (n : ℂ), by simp⟩ := by
  ext n
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  change (∑ d ∈ n.divisors, (d.totient : ℂ)) = (n : ℂ)
  exact_mod_cast Nat.sum_totient n

theorem LSeriesSummable_totient {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable totientArithmetic s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1, fun n _hn ↦ ?_⟩
  simpa [totientArithmetic, show (2 : ℝ) - 1 = 1 by norm_num] using
    (Nat.cast_le (α := ℝ)).mpr (Nat.totient_le n)

theorem LSeries_natural_eq_zeta_shift {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n : ℕ ↦ (n : ℂ)) s = riemannZeta (s - 1) := by
  have hs1 : 1 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1]
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [ArithmeticFunction.zeta_apply, hn, if_false, Nat.cast_one]
    rw [Complex.cpow_sub s 1 (by exact_mod_cast hn), Complex.cpow_one, one_div_div]

/-- The totient series is evaluated, rather than taken as a zeta-quotient definition. -/
theorem LSeries_totient_eq_zeta_quotient {s : ℂ} (hs : 2 < s.re) :
    LSeries totientArithmetic s = riemannZeta (s - 1) / riemannZeta s := by
  have hs1 : 1 < s.re := by linarith
  apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs1)).mpr
  have hm := ArithmeticFunction.LSeries_mul' (f := totientArithmetic)
    (g := (ζ : ArithmeticFunction ℂ)) (LSeriesSummable_totient hs)
    (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1)
  rw [totientArithmetic_mul_zeta] at hm
  simp only [ArithmeticFunction.natCoe_apply] at hm
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1] at hm
  exact hm.symm.trans (LSeries_natural_eq_zeta_shift hs)

theorem hasSum_totient_zeta_quotient {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (n.totient : ℂ) / (n : ℂ) ^ (2 * s))
      (riemannZeta (2 * s - 1) / riemannZeta (2 * s)) := by
  have h2 : 2 < (2 * s).re := by norm_num [Complex.mul_re]; linarith
  have h := (LSeriesSummable_totient h2).LSeriesHasSum
  rw [LSeries_totient_eq_zeta_quotient h2] at h
  apply HasSum.congr_fun h
  intro n
  by_cases hn : n = 0 <;> simp [LSeries.term, totientArithmetic, hn]

/-- The gamma-weighted arithmetic series equals the previously defined quotient.
EisensteinConstantTerm proves its identification with the Fourier constant term. -/
theorem modularScattering_eq_gamma_totient {s : ℂ} (hs : 1 < s.re) :
    modularScattering s =
      Complex.Gammaℝ (2 * s - 1) / Complex.Gammaℝ (2 * s) *
        LSeries totientArithmetic (2 * s) := by
  have h2 : 2 < (2 * s).re := by norm_num [Complex.mul_re]; linarith
  have hn : 1 < (2 * s - 1).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hd : 1 < (2 * s).re := by linarith
  have hn0 : 2 * s - 1 ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re] at hn
    linarith
  have hd0 : 2 * s ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re] at hd
    linarith
  rw [modularScattering, LSeries_totient_eq_zeta_quotient h2,
    riemannZeta_def_of_ne_zero hn0, riemannZeta_def_of_ne_zero hd0]
  field_simp [Complex.Gammaℝ_ne_zero_of_re_pos (by linarith : 0 < (2 * s - 1).re),
    Complex.Gammaℝ_ne_zero_of_re_pos (by linarith : 0 < (2 * s).re)]

end SelbergZeta
