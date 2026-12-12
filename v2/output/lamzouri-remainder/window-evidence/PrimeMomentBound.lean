import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient

namespace CompactDualSpectrum

/-- A prime has a single Euler factor. -/
theorem prod_one_sub_primeFactors_of_prime {n : ℕ} (hn : n.Prime) :
    (∏ p ∈ n.primeFactors, (1 - (p : ℤ))) = 1 - (n : ℤ) := by
  rw [hn.primeFactors, Finset.prod_singleton]

/-- For composites, the absolute product divides the totient, which is strictly below n − 1. -/
theorem abs_prod_one_sub_primeFactors_lt {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) :
    |∏ p ∈ n.primeFactors, (1 - (p : ℤ))| < (n : ℤ) - 1 := by
  have hn0 : 0 < n := by omega
  have hdvd : (∏ p ∈ n.primeFactors, (p - 1)) ∣ n.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_left _ _
  have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hn0) hdvd
  have hneq := mt (Nat.totient_eq_iff_prime hn0).mp hc
  have hlt := Nat.totient_lt n hn
  have habs : |∏ p ∈ n.primeFactors, (1 - (p : ℤ))| =
      ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℤ) := by
    rw [Finset.abs_prod, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [abs_of_nonpos (by omega : 1 - (p : ℤ) ≤ 0)]
    omega
  rw [habs]
  omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.prod_one_sub_primeFactors_of_prime
#print axioms CompactDualSpectrum.abs_prod_one_sub_primeFactors_lt
