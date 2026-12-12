import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The first derivative of the coprimality polynomial at −1 can be evaluated
by sieving one prime at a time. For an odd modulus, scaling indices by
any divisor preserves their parity.
-/

namespace CompactDualSpectrum
open Finset

/-- The signed first moment of the reduced residues. -/
def primeAlternatingMoment (n : ℕ) : ℤ :=
  ∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), (k : ℤ) * (-1 : ℤ) ^ (k + 1)

/-- Consecutive odd-even pairs each contribute −1. -/
theorem two_mul_alternating_sum_odd {n : ℕ} (ho : Odd n) :
    2 * (∑ k ∈ range n, (k : ℤ) * (-1 : ℤ) ^ (k + 1)) = 1 - (n : ℤ) := by
  obtain ⟨m, rfl⟩ := ho
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hz : (-1 : ℤ) ^ (2 * m + 1) = -1 := (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, sum_range_succ,
      sum_range_succ, pow_succ _ (2 * m + 1 + 1), pow_succ _ (2 * m + 1), hz]
    push_cast at ih ⊢
    linarith

private def altWeight (k : ℕ) : ℤ := (k : ℤ) * (-1 : ℤ) ^ (k + 1)

private def sift (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range n).filter (fun k ↦ ∀ q ∈ s, ¬q ∣ k)

private def siftSum (s : Finset ℕ) (n : ℕ) : ℤ := ∑ k ∈ sift n s, altWeight k

/-- The new exclusions are exactly the multiples of p whose quotients
survive all the previous exclusions. -/
private theorem siftSum_insert (s : Finset ℕ) (p m : ℕ) (hp : p.Prime) (ho : Odd p)
    (hs : ∀ q ∈ s, q.Prime ∧ ¬q ∣ p) :
    siftSum (insert p s) (p * m) = siftSum s (p * m) - (p : ℤ) * siftSum s m := by
  have hpart : sift (p * m) (insert p s) = (sift (p * m) s).filter (fun k ↦ ¬p ∣ k) := by
    ext k
    simp [sift, and_left_comm, and_comm]
  have hmem (k : ℕ) : p * k ∈ (sift (p * m) s).filter (fun k ↦ p ∣ k) ↔ k ∈ sift m s := by
    simp only [sift, mem_filter, mem_range, Nat.mul_lt_mul_left hp.pos, dvd_mul_right, and_true]
    refine and_congr_right (fun _ ↦ forall_congr' (fun q ↦ forall_congr' (fun hq ↦ ?_)))
    rw [(hs q hq).1.dvd_mul, or_iff_right (hs q hq).2]
  have hmul : (p : ℤ) * siftSum s m =
      ∑ k ∈ (sift (p * m) s).filter (fun k ↦ p ∣ k), altWeight k := by
    unfold siftSum
    rw [mul_sum]
    apply sum_bij (fun k _ ↦ p * k)
    · exact fun k hk ↦ (hmem k).mpr hk
    · exact fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro j hj
      obtain ⟨k, rfl⟩ := (mem_filter.mp hj).2
      exact ⟨k, (hmem k).mp hj, rfl⟩
    · intro k _
      simp only [altWeight, pow_succ, pow_mul, ho.neg_one_pow, Nat.cast_mul]
      ring
  rw [hmul]
  unfold siftSum
  rw [hpart, eq_sub_iff_add_eq]
  exact sum_filter_not_add_sum_filter (sift (p * m) s) (fun k ↦ p ∣ k) altWeight

/-- The correction for the empty sieve disappears as soon as a prime is removed. -/
private theorem sift_two (s : Finset ℕ) {n : ℕ} (ho : Odd n)
    (hs : ∀ q ∈ s, q.Prime ∧ q ∣ n) :
    2 * siftSum s n = (∏ q ∈ s, (1 - (q : ℤ))) - if s = ∅ then (n : ℤ) else 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simpa [siftSum, sift, altWeight] using two_mul_alternating_sum_odd ho
  | @insert p s hp ih =>
    obtain ⟨hprime, hdiv⟩ := hs p (mem_insert_self ..)
    obtain ⟨m, rfl⟩ := hdiv
    obtain ⟨hop, hom⟩ := Nat.odd_mul.mp ho
    have hs₁ (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hsep (q) (hq : q ∈ s) : q.Prime ∧ ¬q ∣ p := by
      have hqprime := (hs₁ q hq).1
      exact ⟨hqprime, fun h ↦ hp ((Nat.prime_dvd_prime_iff_eq hqprime hprime).mp h ▸ hq)⟩
    have hs₂ (q) (hq : q ∈ s) : q.Prime ∧ q ∣ m := by
      obtain ⟨hqp, hqd⟩ := hs₁ q hq
      exact ⟨hqp, (hqp.dvd_mul.mp hqd).resolve_left (hsep q hq).2⟩
    rw [siftSum_insert s p m hprime hop hsep, prod_insert hp, if_neg (insert_nonempty p s).ne_empty,
      mul_sub, mul_left_comm (2 : ℤ) (p : ℤ), ih ho hs₁, ih hom hs₂]
    push_cast
    split <;> ring

/-- For odd n > 1 the signed first moment depends only on the distinct prime divisors. -/
theorem two_mul_primeAlternatingMoment_odd {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    2 * primeAlternatingMoment n = ∏ p ∈ n.primeFactors, (1 - (p : ℤ)) := by
  have hne := (Nat.nonempty_primeFactors.mpr hn).ne_empty
  have hsift : sift n n.primeFactors = (range n).filter (fun k ↦ k.Coprime n) := by
    ext k
    simp only [sift, mem_filter]
    refine and_congr_right (fun _ ↦ ?_)
    constructor
    · intro h
      by_contra hnc
      obtain ⟨p, hp, hpk, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      exact h p (hp.mem_primeFactors hpn (by omega)) hpk
    · intro h p hp hpk
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, Nat.prime_of_mem_primeFactors hp, hpk, Nat.dvd_of_mem_primeFactors hp⟩ h
  simpa only [siftSum, hsift, altWeight, if_neg hne, sub_zero, primeAlternatingMoment]
    using sift_two n.primeFactors ho (fun _ hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.two_mul_alternating_sum_odd
#print axioms CompactDualSpectrum.two_mul_primeAlternatingMoment_odd
