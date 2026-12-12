import Mathlib.NumberTheory.Fermat

/-!
Proth's sufficient condition. The multiplicative order of the witness raised
to the cofactor forces every prime divisor to exceed the square root.
-/

namespace CompactDualSpectrum

/-- A witness with half-power −1 certifies primality when the known power of
two exceeds the cofactor. The cofactor itself need not be odd. -/
theorem prime_of_proth_witness {n k b : ℕ} (hb : 0 < b) (hk : 0 < k)
    (hlt : k < 2 ^ b) (he : n = k * 2 ^ b + 1) (a : ZMod n)
    (ha : a ^ ((n - 1) / 2) = -1) : n.Prime := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hpos : 0 < k * 2 ^ (d + 1) := Nat.mul_pos hk (by positivity)
  have hgt : 1 < n := by rw [he]; exact Nat.succ_lt_succ hpos
  haveI : NeZero n := ⟨(Nat.zero_lt_of_lt hgt).ne'⟩
  have hp := Nat.minFac_prime hgt.ne'
  have hodd : Odd n := by
    refine ⟨k * 2 ^ d, ?_⟩
    rw [he, pow_succ, ← mul_assoc, mul_comm _ 2]
  have hdiv : n ∣ (a.val ^ k) ^ (2 ^ d) + 1 := by
    have hhalf : (n - 1) / 2 = k * 2 ^ d := by
      rw [he, Nat.add_sub_cancel, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ Nat.two_pos]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
      ZMod.natCast_zmod_val, ← pow_mul, ← hhalf, ha, neg_add_cancel]
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp
    (hodd.ne_two_of_dvd_nat (Nat.minFac_dvd n)) ((Nat.minFac_dvd n).trans hdiv)
  have hjpos : 0 < j := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul, zero_add] at hj
    exact hp.ne_one hj
  have hlarge : 2 ^ (d + 1) < n.minFac := by
    rw [hj]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hjpos)
  by_contra hcomposite
  have hsq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hgt) hcomposite
  have hupper : n ≤ (2 ^ (d + 1)) ^ 2 := by
    rw [he, sq]
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  exact (not_lt_of_ge (hsq.trans hupper)) (Nat.pow_lt_pow_left hlarge (by decide))

end CompactDualSpectrum

#print axioms CompactDualSpectrum.prime_of_proth_witness
