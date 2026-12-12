import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Factorization

namespace CompactDualSpectrum

/-- Each step in the central binomial coefficients at least doubles the previous value. -/
theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ m.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
    rw [Nat.succ_eq_add_one, Nat.succ_mul_centralBinom_succ, pow_succ', ← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-- Every positive integer below 2^m misses some prime power at most 2m.
The central binomial coefficient provides the needed prime powers without computing an lcm. -/
theorem exists_small_prime_power_nondivisor {P m : ℕ} (hP : 0 < P) (hlt : P < 2 ^ m) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e ≤ 2 * m ∧ ¬ p ^ e ∣ P := by
  have hm : 0 < m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hlt
    omega
  have hnot : ¬ m.centralBinom ∣ P :=
    fun h => (hlt.trans_le (two_pow_le_centralBinom m)).not_ge (Nat.le_of_dvd hP h)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_ne_zero m) hP.ne'] at hnot
  obtain ⟨p, hp⟩ := not_forall.mp hnot
  obtain ⟨hprime, hlarge⟩ := Classical.not_imp.mp hp
  refine ⟨p, m.centralBinom.factorization p, hprime, by omega, ?_, ?_⟩
  · exact Nat.pow_factorization_choose_le (Nat.mul_pos (by decide) hm)
  · exact mt (hprime.pow_dvd_iff_le_factorization hP.ne').mp hlarge

end CompactDualSpectrum

#print axioms CompactDualSpectrum.two_pow_le_centralBinom
#print axioms CompactDualSpectrum.exists_small_prime_power_nondivisor
