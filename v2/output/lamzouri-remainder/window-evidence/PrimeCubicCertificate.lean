import PrimePeriodFourier
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# A primality certificate from the tripled reciprocal modes

Above any prime divisor p, Frobenius fixes a prime-field pair sum.
It either fixes the mode or interchanges it with its reciprocal.
Thus the mode order divides p - 1 or p + 1. Two successive values of
the pair sum certify a large exact power of three in that order.
-/

namespace CompactDualSpectrum

open Polynomial in
/-- Every prescribed pair sum has a nonzero mode over the algebraic closure. -/
theorem gaussianPair_exists {K : Type*} [Field K] [IsAlgClosed K] (x : K) :
    ∃ z : K, z ≠ 0 ∧ gaussianPair z = x := by
  let f : K[X] := C 1 * X ^ 2 + C (-x) * X + C 1
  have hdeg : f.degree ≠ 0 := by
    unfold f
    rw [degree_quadratic one_ne_zero]
    norm_num
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f hdeg
  simp only [IsRoot, f, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul] at hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  refine ⟨z, hz0, mul_right_cancel₀ hz0 ?_⟩
  rw [gaussianPair, add_mul, inv_mul_cancel₀ hz0]
  linear_combination hz

/-- A reciprocal pair rational over the prime field forces one of two orders. -/
theorem gaussianPair_order_dvd {K : Type*} [Field K] {p x : ℕ} [CharP K p]
    (hp : p.Prime) {z : K} (hz : z ≠ 0) (hx : gaussianPair z = (x : K)) :
    orderOf z ∣ p - 1 ∨ orderOf z ∣ p + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hf : gaussianPair (z ^ p) = gaussianPair z := by
    have he : gaussianPair (z ^ p) = (gaussianPair z) ^ p := by
      rw [gaussianPair, gaussianPair, add_pow_char, inv_pow]
    rw [he, hx]
    exact map_natCast (frobenius K p) x
  rcases (gaussianPair_eq_iff (pow_ne_zero p hz) hz).mp hf with he | he
  · left
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ hz
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le, he, one_mul]
  · right
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_succ, he])

/-- The last two tripling values determine the exact order outside characteristic three. -/
theorem cubic_pair_order {K : Type*} [Field K] {k : ℕ} {z : K} (hz : z ≠ 0)
    (h3 : (3 : K) ≠ 0) (hprev : gaussianPair (z ^ (3 ^ k)) = -1)
    (hlast : gaussianPair (z ^ (3 ^ (k + 1))) = 2) : orderOf z = 3 ^ (k + 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime_pow
  · intro he
    rw [he, gaussianPair, inv_one] at hprev
    apply h3
    linear_combination hprev
  · have hpair : gaussianPair (z ^ (3 ^ (k + 1))) = gaussianPair (1 : K) := by
      rw [hlast, gaussianPair, inv_one, one_add_one_eq_two]
    simpa using (gaussianPair_eq_iff (pow_ne_zero _ hz) one_ne_zero).mp hpair

/-- A tripling certificate large enough to exclude the least factor proves primality. -/
theorem cubic_certificate {n x k : ℕ} (hn : 1 < n) (h3 : ¬ 3 ∣ n)
    (hsize : n.sqrt + 1 < 3 ^ (k + 1))
    (h : ∀ (p : ℕ) (hp : p.Prime), p ∣ n →
      letI : Fact p.Prime := ⟨hp⟩
      ∀ z : AlgebraicClosure (ZMod p), z ≠ 0 → gaussianPair z = (x : AlgebraicClosure (ZMod p)) →
        gaussianPair (z ^ (3 ^ k)) = -1 ∧ gaussianPair (z ^ (3 ^ (k + 1))) = 2) :
    n.Prime := by
  by_contra hcomp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hle : p ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]
    exact Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hn) hcomp)
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have h3K : (3 : K) ≠ 0 := by
    have hp3 : ¬ p ∣ 3 := by
      intro he
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp he ▸ hpn)
    simpa using (CharP.cast_eq_zero_iff K p 3).not.mpr hp3
  obtain ⟨z, hz, hx⟩ := gaussianPair_exists (x : K)
  obtain ⟨hprev, hlast⟩ := h p hp hpn z hz hx
  have hord := cubic_pair_order hz h3K hprev hlast
  rcases gaussianPair_order_dvd hp hz hx with hd | hd
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianPair_exists
#print axioms CompactDualSpectrum.gaussianPair_order_dvd
#print axioms CompactDualSpectrum.cubic_pair_order
#print axioms CompactDualSpectrum.cubic_certificate
