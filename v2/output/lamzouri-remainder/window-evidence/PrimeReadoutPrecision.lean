import PrimeSeventyCode

/-!
# Absolute separation in the unnormalized Fourier representatives

All nonconstant powers of a parameter of modulus at most one are bounded
by its modulus. Each Fourier phase has norm one. For the two opposite
public points this makes the all-ones vector an extremely close common
approximation. The bounds refer to these exact representatives and to
absolute error in each complex coordinate.
-/

namespace CompactDualSpectrum.Readout

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint)
open CompactDualSpectrum.Seventy

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The denominator (1 + x + x²)³ exceeds 2^1524 at the base abscissa. -/
theorem base_tag_bound : ‖Direct.tag 2 basePoint‖ ≤ (1/2 : ℝ)^1524 := by
  have hraw : Direct.raw basePoint = some (xR, yR) := by decide +kernel
  have hden : 2^1524 ≤ Direct.denom 2 xR := by decide +kernel
  have hcast : (2 : ℝ)^1524 ≤ (Direct.denom 2 xR : ℝ) := by exact_mod_cast hden
  rw [Direct.tag, hraw, Direct.signed, if_pos (by decide +kernel), Direct.amplitude,
    Rat.cast_inv, Rat.cast_natCast, norm_inv, Complex.norm_natCast, one_div, inv_pow]
  exact inv_anti₀ (by positivity) hcast

/-- A coordinatewise bound by the sum of the norms of the nonconstant terms. -/
theorem vector_to_one (P : P256.E.Point) (hp : ‖Direct.tag 2 P‖ ≤ 1) (k : Fin 70) :
    ‖vector P k - 1‖ ≤ 70 * ‖Direct.tag 2 P‖ := by
  have phase (j : Fin 70) : ‖ζ ^ (j.val * k.val)‖ = 1 := by
    rw [norm_pow, primitive.norm'_eq_one (by decide), one_pow]
  have h0 : Direct.tag 2 0 = 0 := by simp [Direct.tag, Direct.raw, Direct.signed]
  rw [← vector_zero k, vector, vector, dft_apply, dft_apply, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin 70, ‖Direct.tag 2 P‖ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = 0
      · rw [hj, raw_first, raw_first, sub_self, norm_zero]
        exact norm_nonneg _
      · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
        rw [raw_power, raw_power, h0, zero_pow hj', zero_mul, sub_zero, norm_mul,
          phase, mul_one, norm_pow]
        exact pow_le_of_le_one (norm_nonneg _) hp hj'
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private theorem small_vector (P : P256.E.Point)
    (h : ‖Direct.tag 2 P‖ ≤ (1/2 : ℝ)^1524) (k : Fin 70) :
    ‖vector P k - 1‖ < (1/2 : ℝ)^1517 := by
  have hu : ‖Direct.tag 2 P‖ ≤ 1 :=
    h.trans (pow_le_one₀ (by norm_num) (by norm_num))
  calc
    _ ≤ 70 * ‖Direct.tag 2 P‖ := vector_to_one P hu k
    _ ≤ 70 * (1/2 : ℝ)^1524 := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = (70 * (1/2 : ℝ)^7) * (1/2 : ℝ)^1517 := by
      rw [show 1524 = 7 + 1517 by decide, pow_add, mul_assoc]
    _ < 1 * (1/2 : ℝ)^1517 := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = _ := one_mul _

/-- The identity's representative is simultaneously close to both opposite points. -/
theorem common_approximation (k : Fin 70) :
    ‖vector basePoint k - 1‖ < (1/2 : ℝ)^1517 ∧
    ‖vector (-basePoint) k - 1‖ < (1/2 : ℝ)^1517 := by
  refine ⟨small_vector _ base_tag_bound _, small_vector _ ?_ _⟩
  rw [Direct.tag, Direct.signed_neg, Rat.cast_neg, norm_neg]
  exact base_tag_bound

theorem close_pair :
    basePoint ≠ -basePoint ∧ ∀ j : Fin 70,
      ‖vector basePoint j - vector (-basePoint) j‖ < (1/2 : ℝ)^1516 := by
  constructor
  · intro he
    have h2 : (2 : ℕ) • basePoint = 0 := by rw [two_nsmul, add_eq_zero_iff_eq_neg]; exact he
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
    rw [Transport.base_order] at h
    exact (show ¬ nR ∣ 2 by decide +kernel) h
  · intro j
    obtain ⟨hp, hn⟩ := common_approximation j
    calc
      _ ≤ ‖vector basePoint j - 1‖ + ‖1 - vector (-basePoint) j‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < (1/2 : ℝ)^1517 + (1/2 : ℝ)^1517 := by
        rw [norm_sub_rev 1]
        exact add_lt_add hp hn
      _ = (1/2 : ℝ)^1516 := by
        rw [show 1517 = 1516 + 1 by decide, pow_succ, ← mul_two, mul_assoc,
          show (1/2 : ℝ) * 2 = 1 by norm_num, mul_one]

#print axioms base_tag_bound
#print axioms vector_to_one
#print axioms common_approximation
#print axioms close_pair

end CompactDualSpectrum.Readout
