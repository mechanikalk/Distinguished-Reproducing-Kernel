import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.FieldTheory.Finite.Basic

namespace CompactDualSpectrum

/-- For an odd prime exponent, every prime factor of the Mersenne number is 1 modulo 2p. -/
theorem two_mul_dvd_sub_one_of_dvd_mersenne {p q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) : 2 * p ∣ q - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have hcast := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hne : (2 : ZMod q) ≠ 1 := by
    rw [← one_add_one_eq_two, ne_eq, add_eq_left]
    exact one_ne_zero
  have hpd : p ∣ q - 1 := by
    rw [← orderOf_eq_prime hpow hne]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hp.not_dvd_one hpd
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd ⟨k, by omega⟩ hpd

/-- Product of the candidates congruent to 1 modulo d from 2 up to the square root. -/
def progressionMode (n d : ℕ) : ℕ :=
  ∏ i ∈ Finset.range ((n.sqrt - 1) / d), (d * (i + 1) + 1)

/-- A single gcd suffices whenever the prime divisors have a known common congruence. -/
theorem prime_iff_coprime_progression {n d : ℕ} (hn : 1 < n) (hd : 0 < d)
    (hclass : ∀ q : ℕ, q.Prime → q ∣ n → d ∣ q - 1) :
    n.Prime ↔ n.Coprime (progressionMode n d) := by
  rw [progressionMode, Nat.coprime_prod_right_iff]
  constructor
  · intro hp i hi
    have hmul := (Nat.le_div_iff_mul_le hd).mp (Finset.mem_range.mp hi)
    rw [Nat.mul_comm, Nat.succ_eq_add_one] at hmul
    have hlt := Nat.sqrt_lt_self hn
    exact hp.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (Nat.succ_pos _) h
      omega
  · intro hc
    by_contra hcomp
    have hq := Nat.minFac_prime hn.ne'
    have hqd := Nat.minFac_dvd n
    have hqle : n.minFac ≤ n.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hcomp)
    obtain ⟨k, hk⟩ := hclass _ hq hqd
    have hq2 := hq.two_le
    cases k with
    | zero =>
      simp at hk
      omega
    | succ i =>
      have hi : i ∈ Finset.range ((n.sqrt - 1) / d) := by
        apply Finset.mem_range.mpr
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [Nat.mul_comm, ← hk]
        omega
      have hcop := hc i hi
      apply Nat.Prime.not_coprime_iff_dvd.mpr _ hcop
      exact ⟨n.minFac, hq, hqd, dvd_of_eq (by omega)⟩

theorem mersenne_prime_iff_coprime_progression {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (2 ^ p - 1 : ℕ).Prime ↔ Nat.Coprime (2 ^ p - 1) (progressionMode (2 ^ p - 1) (2 * p)) := by
  have hpow : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp.two_le
  exact prime_iff_coprime_progression (by omega) (Nat.mul_pos (by decide) hp.pos)
    (fun _ => two_mul_dvd_sub_one_of_dvd_mersenne hp hodd)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.two_mul_dvd_sub_one_of_dvd_mersenne
#print axioms CompactDualSpectrum.prime_iff_coprime_progression
#print axioms CompactDualSpectrum.mersenne_prime_iff_coprime_progression
