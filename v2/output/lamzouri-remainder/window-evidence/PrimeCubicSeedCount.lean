import PrimeCubicSeeds

/-!
# Exact number of seeds at a given tripling level

For a primitive mode of order 3^(k+1), the exponents 3i+1 select one
representative of every primitive reciprocal pair. Their prime-field
pair sums are exactly the successful seeds modulo the prime.
-/

namespace CompactDualSpectrum

private theorem cubic_representative {j k : ℕ} (hj : j < 3 ^ (k + 1)) (h3 : ¬ 3 ∣ j) :
    ∃ i < 3 ^ k, 3 * i + 1 = j ∨ 3 * i + 1 + j = 3 ^ (k + 1) := by
  rw [pow_succ] at hj ⊢
  by_cases h : j % 3 = 1
  · exact ⟨j / 3, by omega, Or.inl (by omega)⟩
  · exact ⟨3 ^ k - j / 3 - 1, by omega, Or.inr (by omega)⟩

private theorem cubic_representatives_injective {K : Type*} [Field K] {k : ℕ}
    {z : K} (hz : IsPrimitiveRoot z (3 ^ (k + 1))) {i j : ℕ}
    (hi : i < 3 ^ k) (hj : j < 3 ^ k)
    (he : gaussianPair (z ^ (3 * i + 1)) = gaussianPair (z ^ (3 * j + 1))) : i = j := by
  have hz0 := hz.ne_zero (by positivity)
  rcases (gaussianPair_eq_iff (pow_ne_zero _ hz0) (pow_ne_zero _ hz0)).mp he with h | h
  · have e := hz.pow_inj (by rw [pow_succ]; omega) (by rw [pow_succ]; omega) h
    omega
  · rw [← pow_add, hz.pow_eq_one_iff_dvd] at h
    have h3 := (dvd_pow_self 3 (Nat.succ_ne_zero k)).trans h
    omega

/-- When the order condition holds, exactly 3^k residues hit -1 at level k. -/
theorem cubic_seed_count {n k : ℕ} (hp : n.Prime) (h3 : n ≠ 3)
    (hd : 3 ^ (k + 1) ∣ n - 1 ∨ 3 ^ (k + 1) ∣ n + 1) :
    ((Finset.range n).filter fun x => cubicMode n x k = -1).card = 3 ^ k := by
  haveI : Fact n.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod n)
  have h3K : (3 : K) ≠ 0 := by
    have hnd : ¬ n ∣ 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).not.mpr h3
    simpa using (CharP.cast_eq_zero_iff K n 3).not.mpr hnd
  have liftSeed (x : ℕ) (hx : cubicMode n x k = -1) :
      ∃ w : K, gaussianPair w = (x : K) ∧ IsPrimitiveRoot w (3 ^ (k + 1)) ∧
        gaussianPair (w ^ (3 ^ k)) = -1 := by
    obtain ⟨w, hw, hpair⟩ := gaussianPair_exists (x : K)
    have hprev : gaussianPair (w ^ (3 ^ k)) = -1 := by
      rw [← cubicMode_pair (dvd_refl n) hw hpair, hx, map_neg, map_one]
    have hlast : gaussianPair (w ^ (3 ^ (k + 1))) = 2 := by
      rw [pow_succ, pow_mul, ← cubicTrace_pair (pow_ne_zero _ hw), hprev, cubicTrace]
      norm_num
    exact ⟨w, hpair, IsPrimitiveRoot.iff_orderOf.mpr (cubic_pair_order hw h3K hprev hlast), hprev⟩
  obtain ⟨x₀, _, hx₀⟩ := (cubic_seed_iff hp h3).mpr hd
  obtain ⟨z, _, hz, hprev⟩ := liftSeed x₀ hx₀
  have hz0 := hz.ne_zero (by positivity)
  let A := (Finset.range n).filter fun x => cubicMode n x k = -1
  have hseed (i : ℕ) : ∃ x ∈ A, gaussianPair (z ^ (3 * i + 1)) = (x : K) := by
    have hc : (3 * i + 1).Coprime 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have hi := hz.pow_of_coprime _ (hc.pow_right (k + 1))
    have hi0 := hi.ne_zero (by positivity)
    obtain ⟨x, hx, hpair⟩ := (gaussianPair_seed_iff hp hi0).mpr (by rw [← hi.eq_orderOf]; exact hd)
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, ?_⟩, hpair⟩
    apply (ZMod.castHom (dvd_refl n) K).injective
    rw [cubicMode_pair (dvd_refl n) hi0 hpair, map_neg, map_one, ← pow_mul,
      add_mul, one_mul, mul_right_comm, mul_comm 3 (3 ^ k), ← pow_succ,
      pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul, hprev]
  choose f hf using hseed
  have him : A = (Finset.range (3 ^ k)).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxlt, hxe⟩ := Finset.mem_filter.mp hx
      obtain ⟨w, hwx, hw, _⟩ := liftSeed x hxe
      obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one hw.pow_eq_one
      have hnd : ¬ 3 ∣ j := by
        intro hdj
        apply hw.pow_ne_one_of_pos_of_lt (by positivity : 3 ^ k ≠ 0)
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
        rw [← he, ← pow_mul, hz.pow_eq_one_iff_dvd, pow_succ, mul_comm j]
        exact Nat.mul_dvd_mul_left _ hdj
      obtain ⟨i, hi, hi'⟩ := cubic_representative hj hnd
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      have hcast : (f i : K) = (x : K) := by
        rw [← (hf i).2, ← hwx, ← he]
        apply (gaussianPair_eq_iff (pow_ne_zero _ hz0) (pow_ne_zero _ hz0)).mpr
        rcases hi' with hi' | hi'
        · exact Or.inl (by rw [hi'])
        · exact Or.inr (by rw [← pow_add, hi', hz.pow_eq_one])
      rwa [CharP.cast_eq_iff_mod_eq K n,
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (hf i).1).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hxlt)] at hcast
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hf i).1
  change A.card = _
  rw [him, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  apply cubic_representatives_injective hz (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  rw [(hf i).2, (hf j).2, he]

/-- Complete count including levels at which no seed can work. -/
theorem cubic_seed_count_eq {n k : ℕ} (hp : n.Prime) (h3 : n ≠ 3) :
    ((Finset.range n).filter fun x => cubicMode n x k = -1).card =
      if 3 ^ (k + 1) ∣ n - 1 ∨ 3 ^ (k + 1) ∣ n + 1 then 3 ^ k else 0 := by
  split
  · next hd => exact cubic_seed_count hp h3 hd
  · next hd =>
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxlt, hxe⟩ := Finset.mem_filter.mp hx
    exact hd ((cubic_seed_iff hp h3).mp ⟨x, Finset.mem_range.mp hxlt, hxe⟩)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.cubic_seed_count
#print axioms CompactDualSpectrum.cubic_seed_count_eq
