import PrimeCubicCertificate
import PrimeCubicModes

/-!
# Existence of seeds for the reciprocal cubic certificate

A primitive order dividing either p - 1 or p + 1 yields a pair sum in
the prime field, even when neither mode is rational over that field.
For the tripling recurrence this gives an exact criterion for a seed
to exist. It does not impose a bound on the first successful seed.
-/

namespace CompactDualSpectrum

/-- A mode and its reciprocal have prime-field sum exactly when the
mode has order dividing p - 1 or p + 1. -/
theorem gaussianPair_seed_iff {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) {z : K} (hz : z ≠ 0) :
    (∃ x : ℕ, x < p ∧ gaussianPair z = (x : K)) ↔
      orderOf z ∣ p - 1 ∨ orderOf z ∣ p + 1 := by
  refine ⟨fun ⟨_, _, hx⟩ => gaussianPair_order_dvd hp hz hx, fun hd => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hfix : gaussianPair (z ^ p) = gaussianPair z := by
    apply (gaussianPair_eq_iff (pow_ne_zero _ hz) hz).mpr
    rcases hd with hm | hp'
    · left
      calc
        z ^ p = z ^ (p - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
        _ = z := by rw [orderOf_dvd_iff_pow_eq_one.mp hm, one_mul]
    · right
      rw [← pow_succ]
      exact orderOf_dvd_iff_pow_eq_one.mp hp'
  have hmem : gaussianPair z ∈ (⊥ : Subfield K) := by
    rw [Subfield.mem_bot_iff_pow_eq_self K p]
    simpa only [gaussianPair, add_pow_char, inv_pow] using hfix
  rw [← ZMod.fieldRange_castHom_eq_bot p, RingHom.mem_fieldRange] at hmem
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u.val, u.val_lt, ?_⟩
  rw [← hu, ← map_natCast (ZMod.castHom (dvd_refl p) K) u.val, ZMod.natCast_zmod_val]

private theorem cubic_pair_primitive {K : Type*} [Field K] {w : K}
    (hw : IsPrimitiveRoot w 3) : gaussianPair w = -1 := by
  have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    linear_combination hw.pow_eq_one
  have hsum := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (hw.ne_one (by decide)))
  have hw0 := hw.ne_zero (by decide)
  apply mul_right_cancel₀ hw0
  rw [gaussianPair, add_mul, inv_mul_cancel₀ hw0]
  linear_combination hsum

/-- Exact coverage of the cubic recurrence among primes other than three. -/
theorem cubic_seed_iff {n k : ℕ} (hp : n.Prime) (h3 : n ≠ 3) :
    (∃ x : ℕ, x < n ∧ cubicMode n x k = -1) ↔
      3 ^ (k + 1) ∣ n - 1 ∨ 3 ^ (k + 1) ∣ n + 1 := by
  haveI : Fact n.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod n)
  have h3K : (3 : K) ≠ 0 := by
    have hnd : ¬ n ∣ 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).not.mpr h3
    simpa using (CharP.cast_eq_zero_iff K n 3).not.mpr hnd
  constructor
  · rintro ⟨x, _, hx⟩
    obtain ⟨z, hz, hpair⟩ := gaussianPair_exists (x : K)
    have hprev : gaussianPair (z ^ (3 ^ k)) = -1 := by
      rw [← cubicMode_pair (dvd_refl n) hz hpair, hx, map_neg, map_one]
    have hlast : gaussianPair (z ^ (3 ^ (k + 1))) = 2 := by
      rw [pow_succ, pow_mul, ← cubicTrace_pair (pow_ne_zero _ hz), hprev, cubicTrace]
      norm_num
    rw [← cubic_pair_order hz h3K hprev hlast]
    exact gaussianPair_order_dvd hp hz hpair
  · intro hd
    haveI : NeZero ((3 ^ (k + 1) : ℕ) : K) := ⟨by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_ne_zero _ h3K⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (3 ^ (k + 1))
    have hz0 := hz.ne_zero (by positivity)
    rw [hz.eq_orderOf] at hd
    obtain ⟨x, hx, hpair⟩ := (gaussianPair_seed_iff hp hz0).mpr hd
    refine ⟨x, hx, ?_⟩
    apply (ZMod.castHom (dvd_refl n) K).injective
    rw [cubicMode_pair (dvd_refl n) hz0 hpair, map_neg, map_one]
    exact cubic_pair_primitive (hz.pow (by positivity) (pow_succ 3 k))

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianPair_seed_iff
#print axioms CompactDualSpectrum.cubic_seed_iff
