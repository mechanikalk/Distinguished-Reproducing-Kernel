import PrimeMinusThreeTangent
import PrimeModeLimits

/-!
# A simultaneous obstruction for all seeds and all coefficients b

For primes 41 modulo 144, 2 and -1 are squares, but 3 is not. Neither
short return is possible at a horizontal tangent. The same progression
avoids the two-adic and three-adic degree conditions. This does not
exclude other points, later elliptic returns or other primality tests.
-/

namespace CompactDualSpectrum

open WeierstrassCurve.Affine

theorem minusThree_no_short_returns {p : ℕ} [Fact p.Prime] (hr : p % 144 = 41)
    {b t y : ZMod p} (ht : t^2 = 1) (hy : y^2 = b - 2*t) :
    4*t*b + 19 ≠ 0 ∧ 8*t*b + 11 ≠ 0 := by
  have h4 : p % 4 = 1 := by omega
  have h3 : p % 3 = 2 := by omega
  have hn : ¬ IsSquare (3 : ZMod p) := by
    have h : legendreSym p 3 = -1 := by
      rw [show (3 : ℤ) = (3 : ℕ) by rfl, ← legendreSym.quadratic_reciprocity_one_mod_four h4
        (by decide : (3 : ℕ) ≠ 2), legendreSym.mod]
      rw_mod_cast [h3]
      norm_num
      rfl
    simpa using (legendreSym.eq_neg_one_iff p).mp h
  have hne : (3 : ZMod p) ≠ 0 := fun h => hn ⟨0, by rw [h, zero_mul]⟩
  have hs : IsSquare (-t) := by
    rcases sq_eq_one_iff.mp ht with h | h
    · rw [h]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · rw [h, neg_neg]; exact ⟨1, by simp⟩
  obtain ⟨u, hu⟩ := hs
  have hu' : u^2 = -t := by rw [sq, ← hu]
  have hs2 : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl (by omega))
  obtain ⟨v, hv⟩ := hs2
  have hv' : v^2 = 2 := by rw [sq, ← hv]
  constructor
  · intro h
    apply hn
    refine ⟨2 * u * y / 3, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hne), mul_pow, mul_pow, hu', hy]
    linear_combination h - 8 * ht
  · intro h
    apply hn
    refine ⟨2 * u * v * y / 3, ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hne), mul_pow, mul_pow, mul_pow, hu', hv', hy]
    linear_combination h - 16 * ht

theorem minusThree_avoids_five_six {p : ℕ} [Fact p.Prime] (hr : p % 144 = 41)
    {b t y : ZMod p} (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t^2 = 1) (hy : 2*y ≠ 0) :
    addOrderOf (Point.some t y h) ≠ 5 ∧ addOrderOf (Point.some t y h) ≠ 6 := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have he := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at he
  simp only [minusThreeCurve] at he
  have hy2 : y^2 = b - 2*t := by linear_combination he + t * ht
  rw [ne_eq, ne_eq, minusThree_order_five_iff h ht hy h3, minusThree_order_six_iff h ht hy h3]
  exact minusThree_no_short_returns hr ht hy2

theorem minusThree_joint_obstruction (bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ p % 144 = 41 ∧
      (∀ b t y : ZMod p, t^2 = 1 → y^2 = b-2*t → 4*t*b+19 ≠ 0 ∧ 8*t*b+11 ≠ 0) ∧
      (∀ x, cubicScreen p x = none) ∧ ¬ kummerDegree p ∣ p-1 ∧ modeAttempt p = none := by
  obtain ⟨p, hgt, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq (max bound (2 ^ 31))
    (q := 144) (a := 41) (by decide) (by decide)
  change p % 144 = 41 at hr
  have hbig : 2 ^ 31 < p := (le_max_right _ _).trans_lt hgt
  haveI : Fact p.Prime := ⟨hp⟩
  have hs (x : ℕ) : cubicScreen p x = none := by
    apply cubicScreen_none hp
    intro a k hk
    have hsq : 2 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
    apply cubicMode_ne_of_no_nine hp (by omega) (by omega) (by omega)
    by_contra! he
    rw [show k = 0 by omega] at hk
    omega
  have h32 : 32 ≤ aksBits p := Nat.succ_le_succ ((Nat.le_log2 hp.ne_zero).mpr hbig.le)
  have hd : ¬ kummerDegree p ∣ p-1 := by
    have hsq := Nat.pow_le_pow_left (show 31 ≤ aksBits p - 1 by omega) 2
    have he : 4 ≤ kummerExponent p :=
      Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr (by omega))
    have h16 : 16 ∣ kummerDegree p := pow_dvd_pow 2 he
    intro h
    have := h16.trans h
    omega
  exact ⟨p, (le_max_left _ _).trans_lt hgt, hp, hr,
    fun _ _ _ ht hy => minusThree_no_short_returns hr ht hy, hs, hd,
    by simp [modeAttempt, hs, hd]⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.minusThree_no_short_returns
#print axioms CompactDualSpectrum.minusThree_avoids_five_six
#print axioms CompactDualSpectrum.minusThree_joint_obstruction
