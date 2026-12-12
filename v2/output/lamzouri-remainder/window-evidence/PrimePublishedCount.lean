import PrimeOrderSearch
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt

/-!
# Comparison with Step 5 of the AKS algorithm

The comparison fixes both the input and the modulus. It counts shifted
congruences only, independently of the work needed to choose the modulus.
-/

namespace CompactDualSpectrum

/-- Number of shifts in Step 5 of Agrawal, Kayal and Saxena's “PRIMES is in P”. -/
noncomputable def publishedChecks (n r : ℕ) : ℕ :=
  ⌊Real.sqrt (r.totient : ℝ) * Real.logb 2 (n : ℝ)⌋₊

/-- The squared integer logarithm is no larger than the published order threshold. -/
theorem published_order_ge {n : ℕ} (hn : 1 < n) :
    (((aksBits n - 1) ^ 2 : ℕ) : ℝ) ≤ (Real.logb 2 n) ^ 2 := by
  have hlog : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn.le)
  rw [aksBits, Nat.add_sub_cancel, Nat.cast_pow, sq, sq]
  exact mul_le_mul (Real.log2_le_logb n) (Real.log2_le_logb n) (Nat.cast_nonneg _) hlog

private theorem reduced_integer_bound (T U : ℕ) (hT : 6 ≤ T) (hU : T ≤ U) :
    3 * (((T + 1) * U + 2) / 4 + 1) ≤ U * T := by
  have hprod := Nat.mul_le_mul_right U hT
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm U T]
  omega

/-- For inputs of at least seven bits and the indicated totient bound,
the reduced shift count is at most one third of Step 5 at the same modulus. -/
theorem three_mul_reduced_le_published {n r : ℕ} (hL : 7 ≤ aksBits n)
    (hU : (aksBits n - 1) ^ 2 ≤ r.totient) :
    3 * ((aksBits n * r.totient.sqrt + 2) / 4 + 1) ≤ publishedChecks n r := by
  rw [aksBits] at hL hU ⊢
  rw [Nat.add_sub_cancel] at hU
  apply le_trans (reduced_integer_bound n.log2 r.totient.sqrt (by omega) (Nat.le_sqrt'.mpr hU))
  unfold publishedChecks
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact mul_le_mul Real.nat_sqrt_le_real_sqrt (Real.log2_le_logb n) (Nat.cast_nonneg _)
    (Real.sqrt_nonneg _)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.published_order_ge
#print axioms CompactDualSpectrum.three_mul_reduced_le_published
