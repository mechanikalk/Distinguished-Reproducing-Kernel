import PrimeMinusThreeTangent

/-!
# Doubling into a horizontal tangent

For a nonsingular affine point G = (x,y), the quadratic harmonic
D₂(x) = x² − 2 enters the slope through 3(D₂(x)+1). Clearing the
denominator of x(2G) − t at a critical value t² = 1 gives a quartic
in x with a linear dependence on the curve parameter b.
-/

namespace CompactDualSpectrum

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] {b x y t x₂ : F}

/-- The usual affine formula, with a nonzero denominator and with
doubling interpreted in the group of nonsingular points. -/
theorem minusThree_double_x (h : (minusThreeCurve b).Nonsingular x y) (hy : 2 * y ≠ 0) :
    minusThreeX ((2 : ℕ) • Point.some x y h) =
      some ((3 * (x ^ 2 - 1) / (2 * y)) ^ 2 - 2 * x) := by
  have hn : y ≠ (minusThreeCurve b).negY x y := by
    rw [← sub_ne_zero, negY]
    simpa only [minusThreeCurve, zero_mul, sub_zero, sub_neg_eq_add, ← two_mul] using hy
  rw [two_nsmul, Point.add_self_of_Y_ne hn, minusThreeX, Option.some.injEq,
    minusThree_slope b x hy, addX]
  simp only [minusThreeCurve]
  ring

/-- The second harmonic enters the numerator. The abscissa of 2G
also depends on the ordinate of G and on the translation by −2x. -/
theorem minusThree_double_harmonic (h : (minusThreeCurve b).Nonsingular x y)
    (hy : 2 * y ≠ 0) (hx : minusThreeX ((2 : ℕ) • Point.some x y h) = some x₂) :
    (2 * y) ^ 2 * (x₂ + 2 * x) = (3 * ((x ^ 2 - 2) + 1)) ^ 2 := by
  rw [minusThree_double_x h hy, Option.some.injEq] at hx
  rw [← hx, sub_add_cancel, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hy)]
  ring

/-- Both critical abscissas have the same preimage formula with t = ±1. -/
theorem minusThree_preimage_factor (h : (minusThreeCurve b).Nonsingular x y)
    (hy : 2 * y ≠ 0) (ht : t ^ 2 = 1)
    (hx : minusThreeX ((2 : ℕ) • Point.some x y h) = some x₂) :
    (2 * y) ^ 2 * (x₂ - t) = (x - t) ^ 4 - 4 * (b - 2 * t) * (2 * x + t) := by
  have he := (equation_iff ..).mp h.1
  simp only [minusThreeCurve] at he
  have hd := minusThree_double_harmonic h hy hx
  linear_combination hd - 4 * (2 * x + t) * he + (-6 * x ^ 2 + 4 * x * t - t ^ 2 - 9) * ht

theorem minusThree_preimage_iff (h : (minusThreeCurve b).Nonsingular x y)
    (hy : 2 * y ≠ 0) (ht : t ^ 2 = 1) :
    minusThreeX ((2 : ℕ) • Point.some x y h) = some t ↔
      (x - t) ^ 4 - 4 * (b - 2 * t) * (2 * x + t) = 0 := by
  have hf := minusThree_preimage_factor h hy ht (minusThree_double_x h hy)
  rw [minusThree_double_x h hy, Option.some.injEq, ← sub_eq_zero,
    ← mul_eq_zero_iff_left (pow_ne_zero 2 hy), hf]

/-- Away from characteristic three, the critical target and the
abscissa of G determine b uniquely when 2G reaches that target. -/
theorem minusThree_preimage_parameter (h : (minusThreeCurve b).Nonsingular x y)
    (hy : 2 * y ≠ 0) (ht : t ^ 2 = 1) (h3 : (3 : F) ≠ 0) :
    minusThreeX ((2 : ℕ) • Point.some x y h) = some t ↔
      2 * x + t ≠ 0 ∧ b = 2 * t + (x - t) ^ 4 / (4 * (2 * x + t)) := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by ring]
    exact pow_ne_zero 2 (left_ne_zero_of_mul hy)
  rw [minusThree_preimage_iff h hy ht, sub_eq_zero]
  by_cases hz : 2 * x + t = 0
  · rw [hz, mul_zero, iff_false_intro (show ¬(0 : F) ≠ 0 from not_not.mpr rfl),
      false_and, iff_false]
    intro he
    have heq := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
    apply h3
    linear_combination t * hz - 2 * t * heq - 3 * ht
  · rw [and_iff_right hz, add_comm (2 * t), ← sub_eq_iff_eq_add,
      eq_div_iff (mul_ne_zero h4 hz)]
    rw [← mul_assoc, mul_comm (b - 2 * t)]
    exact eq_comm

/-- Doubling preserves odd order and halves even order. -/
theorem double_addOrderOf_iff {A : Type*} [AddMonoid A] (G : A) (m : ℕ) :
    addOrderOf ((2 : ℕ) • G) = m ↔
      (Odd m ∧ addOrderOf G = m) ∨ addOrderOf G = 2 * m := by
  rw [addOrderOf_nsmul' _ (by decide), Nat.odd_iff]
  by_cases he : 2 ∣ addOrderOf G
  · rw [Nat.gcd_eq_right he]
    omega
  · have hg := Nat.prime_two.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (addOrderOf G) 2)
    have hne : (addOrderOf G).gcd 2 ≠ 2 := by
      intro h
      exact he (h ▸ Nat.gcd_dvd_left (addOrderOf G) 2)
    rw [hg.resolve_right hne, Nat.div_one]
    omega

/-- If the quartic vanishes, the two short critical orbits translate
to exact conditions on the order of the original point. -/
theorem minusThree_preimage_orders (h : (minusThreeCurve b).Nonsingular x y)
    (hy : 2 * y ≠ 0) (ht : t ^ 2 = 1) (h3 : (3 : F) ≠ 0)
    (hq : (x - t) ^ 4 - 4 * (b - 2 * t) * (2 * x + t) = 0) :
    (addOrderOf (Point.some x y h) = 5 ∨ addOrderOf (Point.some x y h) = 10 ↔
      4 * t * b + 19 = 0) ∧
    (addOrderOf (Point.some x y h) = 12 ↔ 8 * t * b + 11 = 0) := by
  have hx := (minusThree_preimage_iff h hy ht).mpr hq
  have hpoint : ∃ v : F, ∃ hv : (minusThreeCurve b).Nonsingular t v,
      (2 : ℕ) • Point.some x y h = Point.some t v hv := by
    generalize (2 : ℕ) • Point.some x y h = P at hx ⊢
    cases P with
    | zero => contradiction
    | some u v hv =>
      rw [minusThreeX, Option.some.injEq] at hx
      subst u
      exact ⟨v, hv, rfl⟩
  obtain ⟨v, hv, htwo⟩ := hpoint
  have hnv : 2 * v ≠ 0 := by
    have hc := ((nonsingular_iff ..).mp hv).2
    simp only [minusThreeCurve, ht, zero_mul, mul_zero, mul_one, add_zero, add_neg_cancel,
      ne_eq, not_true_eq_false, false_or, sub_zero] at hc
    simpa only [sub_neg_eq_add, ← two_mul] using sub_ne_zero.mpr hc
  rw [← minusThree_order_five_iff hv ht hnv h3, ← minusThree_order_six_iff hv ht hnv h3,
    ← htwo, double_addOrderOf_iff, double_addOrderOf_iff, Nat.odd_iff, Nat.odd_iff]
  norm_num

end CompactDualSpectrum

#print axioms CompactDualSpectrum.minusThree_double_x
#print axioms CompactDualSpectrum.minusThree_double_harmonic
#print axioms CompactDualSpectrum.minusThree_preimage_factor
#print axioms CompactDualSpectrum.minusThree_preimage_iff
#print axioms CompactDualSpectrum.minusThree_preimage_parameter
#print axioms CompactDualSpectrum.double_addOrderOf_iff
#print axioms CompactDualSpectrum.minusThree_preimage_orders
