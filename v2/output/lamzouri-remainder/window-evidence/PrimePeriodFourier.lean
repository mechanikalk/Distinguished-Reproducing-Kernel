import PrimePairedStage

/-!
# Gaussian periods for the two-element subgroup

Pair a Fourier character with its reciprocal. The pair sum records
exactly the square of the exponent modulo the auxiliary prime. The
order of n² then controls the number of distinct pair sums, and every
coprime multiplier acts on this orbit by an additive translation.
-/

namespace CompactDualSpectrum

def gaussianPair {K : Type*} [Field K] (z : K) := z + z⁻¹

def periodPoint {K : Type*} [Field K] (n d : ℕ) [NeZero d] (z : K) (i : ZMod d) :=
  gaussianPair (z ^ (n ^ i.val))

theorem gaussianPair_eq_iff {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    gaussianPair x = gaussianPair y ↔ x = y ∨ x * y = 1 := by
  have key : (gaussianPair x - gaussianPair y) * (x * y) = (x - y) * (x * y - 1) := by
    unfold gaussianPair
    rw [sub_mul, add_mul, add_mul, ← mul_assoc x⁻¹, inv_mul_cancel₀ hx,
      mul_left_comm y⁻¹ x y, inv_mul_cancel₀ hy]
    ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right (mul_ne_zero hx hy), key,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem gaussianPair_pow_eq_iff {K : Type*} [Field K] {r : ℕ} (hr : r.Prime)
    {z : K} (hz : IsPrimitiveRoot z r) (a b : ℕ) :
    gaussianPair (z ^ a) = gaussianPair (z ^ b) ↔
      (a : ZMod r) ^ 2 = (b : ZMod r) ^ 2 := by
  haveI : Fact r.Prime := ⟨hr⟩
  have h0 := (hz.isUnit hr.ne_zero).ne_zero
  rw [gaussianPair_eq_iff (pow_ne_zero a h0) (pow_ne_zero b h0),
    (hz.isOfFinOrder hr.ne_zero).pow_eq_pow_iff_modEq, ← hz.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ← pow_add, hz.pow_eq_one_iff_dvd,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_add, sq_eq_sq_iff_eq_or_eq_neg,
    eq_neg_iff_add_eq_zero]

theorem periodPoint_injective {K : Type*} [Field K] {n d : ℕ} [NeZero d]
    (hr : (2 * d + 1).Prime) (ho : orderOf ((n : ZMod (2 * d + 1)) ^ 2) = d)
    {z : K} (hz : IsPrimitiveRoot z (2 * d + 1)) :
    Function.Injective (periodPoint n d z) := by
  have hprim := IsPrimitiveRoot.iff_orderOf.mpr ho
  intro i j he
  rw [periodPoint, periodPoint, gaussianPair_pow_eq_iff hr hz, Nat.cast_pow, Nat.cast_pow,
    pow_right_comm _ i.val, pow_right_comm _ j.val] at he
  exact ZMod.val_injective d (hprim.pow_inj i.val_lt j.val_lt he)

private theorem periodPoint_move {K : Type*} [Field K] {n d : ℕ} [NeZero d]
    (hr : (2 * d + 1).Prime) (ho : orderOf ((n : ZMod (2 * d + 1)) ^ 2) = d)
    {z : K} (hz : IsPrimitiveRoot z (2 * d + 1)) {m t : ℕ}
    (ht : ((n : ZMod (2 * d + 1)) ^ 2) ^ t = (m : ZMod (2 * d + 1)) ^ 2)
    (i : ZMod d) :
    gaussianPair ((z ^ (n ^ i.val)) ^ m) = periodPoint n d z (i + t) := by
  have hprim := IsPrimitiveRoot.iff_orderOf.mpr ho
  have hval : (i + t).val = (i.val + t) % d := by
    rw [← ZMod.val_natCast d (i.val + t), Nat.cast_add, ZMod.natCast_zmod_val]
  rw [periodPoint, ← pow_mul, gaussianPair_pow_eq_iff hr hz, Nat.cast_mul,
    Nat.cast_pow, mul_pow, ← ht, pow_right_comm _ i.val, ← pow_add,
    pow_eq_pow_mod (i.val + t) hprim.pow_eq_one, hval, Nat.cast_pow,
    pow_right_comm _ ((i.val + t) % d)]

theorem periodPoint_step {K : Type*} [Field K] {n d : ℕ} [NeZero d]
    (hr : (2 * d + 1).Prime) (ho : orderOf ((n : ZMod (2 * d + 1)) ^ 2) = d)
    {z : K} (hz : IsPrimitiveRoot z (2 * d + 1)) (i : ZMod d) :
    gaussianPair ((z ^ (n ^ i.val)) ^ n) = periodPoint n d z (i + 1) := by
  simpa only [Nat.cast_one] using periodPoint_move hr ho hz (m := n) (t := 1) (pow_one _) i

theorem periodPoint_translate {K : Type*} [Field K] {n d : ℕ} [NeZero d]
    (hr : (2 * d + 1).Prime) (ho : orderOf ((n : ZMod (2 * d + 1)) ^ 2) = d)
    {z : K} (hz : IsPrimitiveRoot z (2 * d + 1)) {m : ℕ} (hm : m.Coprime (2 * d + 1)) :
    ∃ t : ZMod d, ∀ i : ZMod d,
      gaussianPair ((z ^ (n ^ i.val)) ^ m) = periodPoint n d z (i + t) := by
  haveI : Fact (2 * d + 1).Prime := ⟨hr⟩
  have hprim := IsPrimitiveRoot.iff_orderOf.mpr ho
  have hpow : ((m : ZMod (2 * d + 1)) ^ 2) ^ d = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one ((ZMod.isUnit_iff_coprime m _).mpr hm).ne_zero
  obtain ⟨t, _, ht⟩ := hprim.eq_pow_of_pow_eq_one hpow
  exact ⟨t, periodPoint_move hr ho hz ht⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianPair_eq_iff
#print axioms CompactDualSpectrum.gaussianPair_pow_eq_iff
#print axioms CompactDualSpectrum.periodPoint_injective
#print axioms CompactDualSpectrum.periodPoint_step
#print axioms CompactDualSpectrum.periodPoint_translate
