import PrimeCyclicCharacters
import Mathlib.Algebra.CharP.Frobenius

/-!
# Reduced exponents and reciprocal shifts

The orbit law at n^i p^j descends to the smaller exponent q^i p^j
when n = p q. Applying the descended law to the inverse character and
using the scalar identity at 1 yields a second family of shifts.
-/

namespace CompactDualSpectrum

private theorem reduced_exponent_shift {n p q r b : ℕ} (hr : 1 < r) (hp : p.Prime)
    (hnq : n = p * q) (h : cyclicShiftLaw n r b) {K : Type*} [Field K] [CharP K p]
    (w : K) (hw : w ^ r = 1) (i j : ℕ) :
    (w + (b : K)) ^ (q ^ i * p ^ j) = w ^ (q ^ i * p ^ j) + (b : K) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hexp : (q ^ i * p ^ j) * p ^ i = n ^ i * p ^ j := by
    rw [hnq, mul_pow, mul_comm _ (p ^ i), ← mul_assoc]
  apply (iterateFrobenius K p i).injective
  rw [map_add, map_natCast, iterateFrobenius_def, iterateFrobenius_def,
    ← pow_mul, ← pow_mul, hexp]
  exact cyclicShiftLaw_orbit hr hp ⟨q, hnq⟩ h w hw i j

private theorem reciprocal_expand {K : Type*} [Field K] {z a : K}
    (hz : z ≠ 0) (ha : a ≠ 0) :
    z + a⁻¹ = (z * a⁻¹) * (z⁻¹ + a) := by
  rw [mul_add, mul_right_comm z _ z⁻¹, mul_inv_cancel₀ hz, one_mul,
    mul_assoc, inv_mul_cancel₀ ha, mul_one, add_comm]

/-- Each tested nonzero shift supplies both the shift and its reciprocal
at every mixed orbit exponent built from q and p. -/
theorem reduced_shift_orbit {n p q r s : ℕ} (hr : 1 < r) (hp : p.Prime)
    (hnq : n = p * q) (hs : ∀ a : ℕ, 1 ≤ a → a ≤ s → cyclicShiftLaw n r a)
    {K : Type*} [Field K] [CharP K p] {z : K} (hz : z ^ r = 1)
    {a : ℕ} (ha : 1 ≤ a) (has : a ≤ s) (han : (a : K) ≠ 0) (i j : ℕ) :
    (z + (a : K)) ^ (q ^ i * p ^ j) = z ^ (q ^ i * p ^ j) + (a : K) ∧
    (z + (a : K)⁻¹) ^ (q ^ i * p ^ j) = z ^ (q ^ i * p ^ j) + (a : K)⁻¹ := by
  refine ⟨reduced_exponent_shift hr hp hnq (hs a ha has) z hz i j, ?_⟩
  have hscalar : (a : K) ^ (q ^ i * p ^ j) = (a : K) := by
    by_cases hone : a = 1
    · simp [hone]
    have h := reduced_exponent_shift hr hp hnq (hs (a - 1) (by omega) (by omega))
      (1 : K) (one_pow r) i j
    have heq : 1 + ((a - 1 : ℕ) : K) = (a : K) := by
      rw [Nat.cast_sub ha, Nat.cast_one, add_comm, sub_add_cancel]
    rwa [one_pow, heq] at h
  have hnz : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : r ≠ 0)] at hz
    exact zero_ne_one hz
  have hinv := reduced_exponent_shift hr hp hnq (hs a ha has) z⁻¹
    (by rw [inv_pow, hz, inv_one]) i j
  rw [reciprocal_expand hnz han, mul_pow, mul_pow, inv_pow, hscalar, hinv, inv_pow,
    ← reciprocal_expand (pow_ne_zero _ hnz) han]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.reduced_shift_orbit
