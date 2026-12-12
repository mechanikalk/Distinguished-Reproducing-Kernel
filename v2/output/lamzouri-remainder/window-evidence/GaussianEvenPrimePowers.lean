import GaussianPrimePowerTail

noncomputable section
namespace CompactDualSpectrum

/-- The ramified prime generates all even prime-power norms with nonzero
Gaussian von Mangoldt weight. -/
theorem even_isPrimePow_iff_two_pow {n : ℕ} (hn : Even n) :
    IsPrimePow n ↔ ∃ k : ℕ, n = 2^(k+1) := by
  constructor
  · intro h
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp h
    have hd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hn.two_dvd
    have he : p = 2 := (hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide) |>.symm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨j, by rw [he]⟩
  · rintro ⟨k, rfl⟩
    exact (isPrimePow_nat_iff _).mpr ⟨2, k+1, Nat.prime_two, Nat.succ_pos _, rfl⟩

/-- The only nonzero even-shell coefficient is log 2, regardless of the
exponent of the surviving power of two. -/
theorem gaussianMangoldt_even {n : ℕ} (hn : Even n) :
    gaussianMangoldt n = if IsPrimePow n then Real.log 2 else 0 := by
  rw [gaussianMangoldt, ZMod.χ₄_nat_eq_if_mod_four, if_pos (Nat.even_iff.mp hn)]
  simp only [Int.cast_zero, add_zero, one_mul]
  by_cases h : IsPrimePow n
  · obtain ⟨k, rfl⟩ := (even_isPrimePow_iff_two_pow hn).mp h
    rw [if_pos h, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  · rw [if_neg h, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]

theorem gaussianMangoldt_even_ne_zero_iff {n : ℕ} (hn : Even n) :
    gaussianMangoldt n ≠ 0 ↔ ∃ k : ℕ, n = 2^(k+1) := by
  rw [gaussianMangoldt_even hn, ← even_isPrimePow_iff_two_pow hn]
  by_cases h : IsPrimePow n <;> norm_num [h]

theorem gaussianMangoldt_two_pow_succ (k : ℕ) :
    gaussianMangoldt (2^(k+1)) = Real.log 2 := by
  have he : Even (2^(k+1)) := by rw [pow_succ]; exact even_two.mul_left _
  exact (gaussianMangoldt_even he).trans (if_pos ((even_isPrimePow_iff_two_pow he).mpr ⟨k, rfl⟩))

/-- The full Gaussian sum with any finite complex window splits into odd
norms and the contribution of the ramified prime powers. -/
theorem gaussianMangoldt_weighted_odd_even (s : Finset ℕ) (W : ℕ → ℂ) :
    ∑ n ∈ s, (gaussianMangoldt n : ℂ) * W n =
      (∑ n ∈ s with Odd n, (gaussianMangoldt n : ℂ) * W n) +
        (Real.log 2 : ℂ) * ∑ n ∈ s with Even n ∧ IsPrimePow n, W n := by
  rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : Even n
  · rw [if_neg (Nat.not_odd_iff_even.mpr hn), gaussianMangoldt_even hn]
    by_cases h : IsPrimePow n <;> simp [hn, h]
  · simp [hn, Nat.not_even_iff_odd.mp hn]

/-- The doubling identity for ideal counts fails for the prime weight
already at the split prime of norm five. -/
theorem gaussianMangoldt_five_ten :
    gaussianMangoldt 5 = 2*Real.log 5 ∧ gaussianMangoldt 10 = 0 := by
  constructor
  · norm_num [gaussianMangoldt, ZMod.χ₄_nat_eq_if_mod_four,
      ArithmeticFunction.vonMangoldt_apply_prime (show Nat.Prime 5 by decide)]
  · rw [gaussianMangoldt_even (by decide), if_neg (by decide)]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.even_isPrimePow_iff_two_pow
#print axioms CompactDualSpectrum.gaussianMangoldt_even
#print axioms CompactDualSpectrum.gaussianMangoldt_even_ne_zero_iff
#print axioms CompactDualSpectrum.gaussianMangoldt_two_pow_succ
#print axioms CompactDualSpectrum.gaussianMangoldt_weighted_odd_even
#print axioms CompactDualSpectrum.gaussianMangoldt_five_ten
