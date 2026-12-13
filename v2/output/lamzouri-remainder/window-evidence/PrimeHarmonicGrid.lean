import PrimePeriodFourier

/-!
# Second harmonics on the coordinate grid and on the cyclic subgroup

A grid modulus is part of the definition of a frequency. A point index
uses the order of the generator. A coordinate phase uses the stated
modulus. In both cases the reciprocal pair forgets orientation.
-/

namespace CompactDualSpectrum

open PrimeChart

/-- Frequency 2a at the full compact response, with the orientation kept. -/
theorem second_grid_response {r : ℕ} (hr : r ≠ 0) {ζ : ℂ} (hz : IsPrimitiveRoot ζ r)
    (a b : ℕ) : modeResponse ((ζ^a)^2) = modeResponse (ζ^b) ↔ 2*a ≡ b [MOD r] := by
  have hu := hz.norm'_eq_one hr
  rw [← pow_mul, mul_comm a, modeResponse_inj (by rw [norm_pow, hu, one_pow])
    (by rw [norm_pow, hu, one_pow]),
    (hz.isOfFinOrder hr).pow_eq_pow_iff_modEq, ← hz.eq_orderOf]

/-- An exact reciprocal match allows either orientation. -/
theorem second_grid_pair {r : ℕ} (hr : r ≠ 0) {K : Type*} [Field K]
    {ζ : K} (hz : IsPrimitiveRoot ζ r) (a b : ℕ) :
    gaussianPair ((ζ^a)^2) = gaussianPair (ζ^b) ↔
      2*a ≡ b [MOD r] ∨ r ∣ 2*a + b := by
  rw [← pow_mul, mul_comm a, gaussianPair_eq_iff (pow_ne_zero _ (hz.ne_zero hr))
    (pow_ne_zero _ (hz.ne_zero hr)), ← pow_add, hz.pow_eq_one_iff_dvd,
    (hz.isOfFinOrder hr).pow_eq_pow_iff_modEq, ← hz.eq_orderOf]

/-- For P = kG the oriented second harmonic locates P = 2G. -/
theorem second_group_response {A : Type*} [AddGroup A] {G P : A}
    (hg : IsOfFinAddOrder G) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (addOrderOf G))
    (k : ℕ) (hP : P = k • G) :
    modeResponse (ζ^2) = modeResponse (ζ^k) ↔ (2 : ℕ) • G = P := by
  rw [hP, hg.nsmul_eq_nsmul_iff_modEq]
  simpa only [pow_one, mul_one] using
    second_grid_response (addOrderOf_pos_iff.mpr hg).ne' hz 1 k

/-- Passing to the reciprocal pair is exactly the ambiguity P = ±2G. -/
theorem second_group_pair {A : Type*} [AddGroup A] {G P : A} (hg : IsOfFinAddOrder G)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ (addOrderOf G)) (k : ℕ) (hP : P = k • G) :
    gaussianPair (ζ^2) = gaussianPair (ζ^k) ↔
      (2 : ℕ) • G = P ∨ (2 : ℕ) • G = -P := by
  have h := second_grid_pair (addOrderOf_pos_iff.mpr hg).ne' hz 1 k
  rw [pow_one, mul_one, ← hg.nsmul_eq_nsmul_iff_modEq,
    addOrderOf_dvd_iff_nsmul_eq_zero, add_nsmul, add_eq_zero_iff_eq_neg] at h
  rw [hP]
  exact h

end CompactDualSpectrum

#print axioms CompactDualSpectrum.second_grid_response
#print axioms CompactDualSpectrum.second_grid_pair
#print axioms CompactDualSpectrum.second_group_response
#print axioms CompactDualSpectrum.second_group_pair
