import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Tactic

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace CompactDualSpectrum

/-- The prime coefficient for the product of the Riemann and mod-four Euler factors. -/
def gaussianMangoldt (n : ℕ) : ℝ :=
  (1 + (ZMod.χ₄ n : ℝ)) * ArithmeticFunction.vonMangoldt n

theorem gaussianMangoldt_bounds (n : ℕ) :
    0 ≤ gaussianMangoldt n ∧ gaussianMangoldt n ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  have ha : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  unfold gaussianMangoldt
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- The character weight at every positive exponent follows the Gaussian Euler factors. -/
theorem gaussianMangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    gaussianMangoldt (p^k) = (1 + (ZMod.χ₄ p : ℝ)^k) * Real.log p := by
  rw [gaussianMangoldt, ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, map_pow, Int.cast_pow]

/-- A window omitting the ramified norm 2 has only split primes in its first-power contribution. -/
theorem gaussian_weighted_prime_part (s : Finset ℕ) (W : ℕ → ℝ) (h2 : W 2 = 0) :
    (∑ p ∈ s with p.Prime, W p * gaussianMangoldt p) =
    ∑ p ∈ s with p.Prime ∧ p % 4 = 1, W p * (2 * Real.log p) := by
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · rcases hp.eq_two_or_odd with rfl | hodd
    · simp [h2]
    · simp only [hp, if_true, true_and, gaussianMangoldt,
        ArithmeticFunction.vonMangoldt_apply_prime hp, ZMod.χ₄_nat_eq_if_mod_four,
        hodd, one_ne_zero, if_false]
      by_cases hs : p % 4 = 1
      · rw [if_pos hs, if_pos hs, Int.cast_one]
        norm_num
      · rw [if_neg hs, if_neg hs, Int.cast_neg, Int.cast_one]
        ring
  · simp [hp]

/-- The arithmetic weights can vary with the cutoff and the packet. Only
their upper bound by twice the ordinary von Mangoldt weight is used. -/
theorem weighted_nonprime_norms_le {Y B : ℝ} (hY : 1 ≤ Y) (hB : 0 ≤ B)
    (W a : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (ha : ∀ n, a n ≤ 2 * vonMangoldt n) :
    (∑ n ∈ Ioc 0 ⌊Y⌋₊ with ¬n.Prime, W n * a n) ≤
        2 * B * (Chebyshev.psi Y - Chebyshev.theta Y) ∧
    2 * B * (Chebyshev.psi Y - Chebyshev.theta Y) ≤ 4 * B * Real.sqrt Y * Real.log Y := by
  constructor
  · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    calc
      W n * a n ≤ W n * (2 * vonMangoldt n) := mul_le_mul_of_nonneg_left (ha n) (hW n).1
      _ ≤ B * (2 * vonMangoldt n) := mul_le_mul_of_nonneg_right (hW n).2 (by
        exact mul_nonneg (by norm_num) vonMangoldt_nonneg)
      _ = 2 * B * vonMangoldt n := by ring
  · have h := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hY)
    calc
      _ ≤ 2 * B * (2 * Real.sqrt Y * Real.log Y) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

/-- For any bounded nonnegative packet omitting norm 2, removing all terms
except primes in the split class costs at most an explicit Chebyshev error. -/
theorem gaussian_sum_sub_split_primes {Y B : ℝ} (hY : 1 ≤ Y) (hB : 0 ≤ B)
    (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n ∧ W n ≤ B) (h2 : W 2 = 0) :
    let s := Ioc 0 ⌊Y⌋₊
    let total := ∑ n ∈ s, W n * gaussianMangoldt n
    let splitPrimes := ∑ p ∈ s with p.Prime ∧ p % 4 = 1, W p * (2 * Real.log p)
    0 ≤ total - splitPrimes ∧ total - splitPrimes ≤ 4 * B * Real.sqrt Y * Real.log Y := by
  dsimp only
  rw [← gaussian_weighted_prime_part _ W h2]
  have hsplit := sum_filter_add_sum_filter_not (Ioc 0 ⌊Y⌋₊) Nat.Prime
    (fun n ↦ W n * gaussianMangoldt n)
  have hrest := weighted_nonprime_norms_le hY hB W gaussianMangoldt hW
    (fun n ↦ (gaussianMangoldt_bounds n).2)
  have hn : 0 ≤ ∑ n ∈ Ioc 0 ⌊Y⌋₊ with ¬n.Prime, W n * gaussianMangoldt n :=
    sum_nonneg fun n _ ↦ mul_nonneg (hW n).1 (gaussianMangoldt_bounds n).1
  rw [← hsplit, add_sub_cancel_left]
  exact ⟨hn, hrest.1.trans hrest.2⟩

private theorem gaussianMangoldt_complex_coeff :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let c : ℕ → ℂ := fun n ↦ (vonMangoldt n : ℂ)
    (fun n ↦ (gaussianMangoldt n : ℂ)) = c + (fun n : ℕ ↦ χ n) * c := by
  funext n
  change ((gaussianMangoldt n : ℝ) : ℂ) = _ + _ * _
  simp [gaussianMangoldt, MulChar.ringHomComp_apply, add_mul]

/-- The sum of the ordinary and twisted von Mangoldt series converges absolutely. -/
theorem gaussianMangoldt_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (gaussianMangoldt n : ℂ)) s := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  rw [gaussianMangoldt_complex_coeff]
  exact (LSeriesSummable_vonMangoldt hs).add (χ.LSeriesSummable_twist_vonMangoldt hs)

/-- On the half-plane of absolute convergence, the coefficients used in the
weighted prime window give the negative logarithmic derivative of the
Gaussian zeta product, with its Riemann and mod-four factors. -/
theorem gaussianMangoldt_LSeries_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    LSeries (fun n ↦ (gaussianMangoldt n : ℂ)) s =
      -deriv (fun z ↦ riemannZeta z * DirichletCharacter.LFunction χ z) s /
        (riemannZeta s * DirichletCharacter.LFunction χ s) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hχ : DirichletCharacter.LFunction χ s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  change LSeries _ s = -deriv (fun z ↦ riemannZeta z * DirichletCharacter.LFunction χ z) s /
    (riemannZeta s * DirichletCharacter.LFunction χ s)
  rw [gaussianMangoldt_complex_coeff,
    LSeries_add (LSeriesSummable_vonMangoldt hs) (χ.LSeriesSummable_twist_vonMangoldt hs),
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, χ.LSeries_twist_vonMangoldt_eq hs,
    ← χ.LFunction_eq_LSeries hs, ← χ.deriv_LFunction_eq_deriv_LSeries hs,
    deriv_fun_mul (differentiableAt_riemannZeta hs1) (χ.differentiableAt_LFunction s (Or.inl hs1))]
  field_simp [hζ, hχ]
  ring


end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianMangoldt_bounds
#print axioms CompactDualSpectrum.gaussianMangoldt_prime_pow
#print axioms CompactDualSpectrum.gaussian_weighted_prime_part
#print axioms CompactDualSpectrum.weighted_nonprime_norms_le
#print axioms CompactDualSpectrum.gaussian_sum_sub_split_primes
#print axioms CompactDualSpectrum.gaussianMangoldt_LSeriesSummable
#print axioms CompactDualSpectrum.gaussianMangoldt_LSeries_eq_neg_logDeriv
