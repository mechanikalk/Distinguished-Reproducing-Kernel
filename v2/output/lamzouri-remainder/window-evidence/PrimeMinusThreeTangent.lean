import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Horizontal tangents on y² = x³ - 3x + b

At either critical abscissa t² = 1, the first doubling is independent
of b. The second doubling detects b and gives an exact criterion for
the abscissa to return. All group operations are on Mathlib's nonsingular
affine points, and the nonverticality hypothesis is explicit.
-/

namespace CompactDualSpectrum

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] {b t y : F}

/-- The short model with linear coefficient −3. -/
def minusThreeCurve (b : F) : WeierstrassCurve.Affine F :=
  ⟨0, 0, 0, -3, b⟩

/-- Keep the point at infinity distinct from every field element. -/
def minusThreeX {b : F} : (minusThreeCurve b).Point → Option F
  | .zero => none
  | .some x _ _ => some x

theorem minusThree_discriminant (b : F) :
    (minusThreeCurve b).Δ = 432 * (4 - b ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, minusThreeCurve]
  ring

private theorem minusThree_nonvertical (b t : F) (hy : 2 * y ≠ 0) :
    y ≠ (minusThreeCurve b).negY t y := by
  rw [← sub_ne_zero, negY]
  simpa only [minusThreeCurve, zero_mul, sub_zero, sub_neg_eq_add, ← two_mul] using hy

theorem minusThree_nonsingular (ht : t ^ 2 = 1) (h : y ^ 2 = b - 2 * t) (hy : 2 * y ≠ 0) :
    (minusThreeCurve b).Nonsingular t y := by
  rw [nonsingular_iff]
  refine ⟨?_, Or.inr (minusThree_nonvertical b t hy)⟩
  rw [equation_iff]
  simp only [minusThreeCurve]
  linear_combination h - t * ht

variable [DecidableEq F]

/-- Cancellation of the derivative at x = ±1. -/
theorem minusThree_slope (b t : F) (hy : 2 * y ≠ 0) :
    (minusThreeCurve b).slope t t y y = 3 * (t ^ 2 - 1) / (2 * y) := by
  rw [slope_of_Y_ne rfl (minusThree_nonvertical b t hy)]
  simp only [negY, minusThreeCurve]
  congr 1 <;> ring

theorem minusThree_horizontal (b : F) (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) :
    (minusThreeCurve b).slope t t y y = 0 := by
  rw [minusThree_slope b t hy, ht, sub_self, mul_zero, zero_div]

/-- The first doubling on the actual group returns (−2t,−y). -/
theorem minusThree_double (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) :
    ∃ h₂ : (minusThreeCurve b).Nonsingular (-2 * t) (-y),
      (2 : ℕ) • Point.some t y h = Point.some (-2 * t) (-y) h₂ := by
  have hn := minusThree_nonvertical b t hy
  have hx : (minusThreeCurve b).addX t t ((minusThreeCurve b).slope t t y y) = -2 * t := by
    rw [minusThree_horizontal b ht hy, addX]
    simp only [minusThreeCurve]
    ring
  have hy' : (minusThreeCurve b).addY t t y ((minusThreeCurve b).slope t t y y) = -y := by
    rw [minusThree_horizontal b ht hy, addY, negAddY, negY]
    simp [minusThreeCurve]
  have h₂ := nonsingular_add h h (fun e ↦ hn e.2)
  rw [hx, hy'] at h₂
  refine ⟨h₂, ?_⟩
  rw [two_nsmul, Point.add_self_of_Y_ne hn, Point.some.injEq]
  exact ⟨hx, hy'⟩

/-- At the next tangent the numerator is 9. -/
theorem minusThree_four (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) :
    minusThreeX ((4 : ℕ) • Point.some t y h) = some (4 * t + (9 / (2 * y)) ^ 2) := by
  obtain ⟨h₂, htwo⟩ := minusThree_double h ht hy
  have hy' : 2 * (-y) ≠ 0 := by rwa [mul_neg, neg_ne_zero]
  have hs : (minusThreeCurve b).slope (-2 * t) (-2 * t) (-y) (-y) = -(9 / (2 * y)) := by
    rw [minusThree_slope _ _ hy', mul_pow, ht, mul_neg, div_neg]
    ring
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_smul, htwo, two_nsmul,
    Point.add_self_of_Y_ne (minusThree_nonvertical _ _ hy'), minusThreeX, Option.some.injEq,
    hs, addX]
  simp only [minusThreeCurve]
  ring

/-- Clearing the denominator isolates the return factor for both signs of t. -/
theorem minusThree_return_factor (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) {x : F}
    (hx : minusThreeX ((4 : ℕ) • Point.some t y h) = some x) :
    (2 * y) ^ 2 * (x - t) = 3 * (4 * t * b + 19) := by
  rw [minusThree_four h ht hy, Option.some.injEq] at hx
  have hy2 : y ^ 2 = b - 2 * t := by
    have he := (equation_iff ..).mp h.1
    simp only [minusThreeCurve] at he
    linear_combination he + t * ht
  rw [← hx, div_pow, mul_sub, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hy),
    mul_pow, hy2]
  linear_combination -24 * ht

/-- For t = 1, the exceptional parameter is 4b = −19.
Characteristic three is singular for every curve in this family. -/
theorem minusThree_return_one_iff (h : (minusThreeCurve b).Nonsingular 1 y)
    (hy : 2 * y ≠ 0) :
    minusThreeX ((4 : ℕ) • Point.some 1 y h) = some 1 ↔ (3 : F) = 0 ∨ 4 * b + 19 = 0 := by
  have ht : (1 : F) ^ 2 = 1 := one_pow _
  have hf := minusThree_return_factor h ht hy (minusThree_four h ht hy)
  rw [minusThree_four h ht hy, Option.some.injEq, ← sub_eq_zero,
    ← mul_eq_zero_iff_left (pow_ne_zero 2 hy), hf, mul_eq_zero, mul_one]

theorem minusThree_return_iff (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) (h3 : (3 : F) ≠ 0) :
    minusThreeX ((4 : ℕ) • Point.some t y h) = some t ↔ 4 * t * b + 19 = 0 := by
  have hf := minusThree_return_factor h ht hy (minusThree_four h ht hy)
  rw [minusThree_four h ht hy, Option.some.injEq, ← sub_eq_zero,
    ← mul_eq_zero_iff_left (pow_ne_zero 2 hy), hf, mul_eq_zero_iff_left h3]

/-- The abscissa stabilizes at −2t instead precisely for this other factor. -/
theorem minusThree_fixed_iff (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) (h3 : (3 : F) ≠ 0) :
    minusThreeX ((4 : ℕ) • Point.some t y h) = some (-2 * t) ↔ 8 * t * b + 11 = 0 := by
  have hf := minusThree_return_factor h ht hy (minusThree_four h ht hy)
  have he := (equation_iff ..).mp h.1
  simp only [minusThreeCurve] at he
  have hy2 : y ^ 2 = b - 2 * t := by linear_combination he + t * ht
  have hf' : (2 * y) ^ 2 * (4 * t + (9 / (2 * y)) ^ 2 - -2 * t) = 3 * (8 * t * b + 11) := by
    linear_combination hf + 12 * t * hy2 - 24 * ht
  rw [minusThree_four h ht hy, Option.some.injEq, ← sub_eq_zero,
    ← mul_eq_zero_iff_left (pow_ne_zero 2 hy), hf', mul_eq_zero_iff_left h3]

omit [DecidableEq F] in
private theorem minusThreeX_iff (h : (minusThreeCurve b).Nonsingular t y)
    (P : (minusThreeCurve b).Point) :
    minusThreeX P = some t ↔ P = Point.some t y h ∨ P = -Point.some t y h := by
  cases P with
  | zero => simp [minusThreeX]
  | some x z h' =>
    rw [minusThreeX, Option.some.injEq]
    exact Point.X_eq_iff

private theorem minusThree_triple_ne_zero (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) (h3 : (3 : F) ≠ 0) :
    (3 : ℕ) • Point.some t y h ≠ 0 := by
  intro he
  have hneg : (2 : ℕ) • Point.some t y h = -Point.some t y h := by
    rw [← add_eq_zero_iff_eq_neg, ← succ_nsmul]
    exact he
  obtain ⟨h₂, htwo⟩ := minusThree_double h ht hy
  rw [htwo, Point.neg_some, Point.some.injEq] at hneg
  apply h3
  linear_combination -t * hneg.1 - 3 * ht

/-- The return is a 5-torsion condition. A return with 4P = P would
require the first doubling to preserve the abscissa, which is impossible. -/
theorem minusThree_order_five_iff (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) (h3 : (3 : F) ≠ 0) :
    addOrderOf (Point.some t y h) = 5 ↔ 4 * t * b + 19 = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : (4 : ℕ) • Point.some t y h ≠ Point.some t y h := by
    intro he
    apply minusThree_triple_ne_zero h ht hy h3
    apply add_right_cancel (b := Point.some t y h)
    rw [zero_add, ← succ_nsmul]
    exact he
  rw [← minusThree_return_iff h ht hy h3, minusThreeX_iff h, or_iff_right hne,
    addOrderOf_eq_prime_iff, and_iff_left (Point.some_ne_zero h),
    ← add_eq_zero_iff_eq_neg, ← succ_nsmul]

/-- The fixed abscissa at the second doubling is a point of order three,
and the initial point then has order exactly six. -/
theorem minusThree_order_six_iff (h : (minusThreeCurve b).Nonsingular t y)
    (ht : t ^ 2 = 1) (hy : 2 * y ≠ 0) (h3 : (3 : F) ≠ 0) :
    addOrderOf (Point.some t y h) = 6 ↔ 8 * t * b + 11 = 0 := by
  obtain ⟨h₂, htwo⟩ := minusThree_double h ht hy
  have hn : (2 : ℕ) • Point.some t y h ≠ 0 := htwo ▸ Point.some_ne_zero h₂
  have hne : (4 : ℕ) • Point.some t y h ≠ (2 : ℕ) • Point.some t y h := by
    intro he
    apply hn
    apply add_right_cancel (b := (2 : ℕ) • Point.some t y h)
    rw [zero_add, ← add_smul]
    exact he
  rw [← minusThree_fixed_iff h ht hy h3, minusThreeX_iff h₂, ← htwo, or_iff_right hne,
    ← add_eq_zero_iff_eq_neg, ← add_smul, show (4 : ℕ) + 2 = 6 by rfl]
  constructor
  · intro ho
    rw [← ho, addOrderOf_nsmul_eq_zero]
  · intro he
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide) he
    intro p hp hd
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hd) with hp2 | hp3
    · obtain rfl := (Nat.prime_two.eq_one_or_self_of_dvd p hp2).resolve_left hp.ne_one
      exact minusThree_triple_ne_zero h ht hy h3
    · obtain rfl := (Nat.prime_three.eq_one_or_self_of_dvd p hp3).resolve_left hp.ne_one
      exact hn

section Example

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- At P = (1,1) on b = 3, the two residue fields have different returns.
The gcd of the cleared difference with 403 simply detects the factor 31. -/
theorem minusThree_example_403 :
    403 = 13 * 31 ∧ Nat.gcd 403 2160 = 1 ∧ Nat.gcd 403 (3 * (4 * 3 + 19)) = 31 ∧
    (minusThreeCurve (3 : ZMod 13)).Δ ≠ 0 ∧ (minusThreeCurve (3 : ZMod 31)).Δ ≠ 0 ∧
    (∃ h : (minusThreeCurve (3 : ZMod 13)).Nonsingular 1 1,
      minusThreeX ((4 : ℕ) • Point.some 1 1 h) = some 8) ∧
    (∃ h : (minusThreeCurve (3 : ZMod 31)).Nonsingular 1 1,
      addOrderOf (Point.some 1 1 h) = 5 ∧ minusThreeX ((4 : ℕ) • Point.some 1 1 h) = some 1) := by
  rw [minusThree_discriminant, minusThree_discriminant]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h : (minusThreeCurve (3 : ZMod 13)).Nonsingular 1 1 :=
      minusThree_nonsingular (by decide) (by decide) (by decide)
    refine ⟨h, ?_⟩
    rw [minusThree_four h (by decide) (by decide)]
    decide
  · have h : (minusThreeCurve (3 : ZMod 31)).Nonsingular 1 1 :=
      minusThree_nonsingular (by decide) (by decide) (by decide)
    refine ⟨h, ?_⟩
    rw [minusThree_order_five_iff h (by decide) (by decide) (by decide),
      minusThree_return_one_iff h (by decide)]
    decide

end Example

end CompactDualSpectrum

#print axioms CompactDualSpectrum.minusThree_discriminant
#print axioms CompactDualSpectrum.minusThree_nonsingular
#print axioms CompactDualSpectrum.minusThree_slope
#print axioms CompactDualSpectrum.minusThree_horizontal
#print axioms CompactDualSpectrum.minusThree_double
#print axioms CompactDualSpectrum.minusThree_four
#print axioms CompactDualSpectrum.minusThree_return_factor
#print axioms CompactDualSpectrum.minusThree_return_one_iff
#print axioms CompactDualSpectrum.minusThree_return_iff
#print axioms CompactDualSpectrum.minusThree_fixed_iff
#print axioms CompactDualSpectrum.minusThree_order_five_iff
#print axioms CompactDualSpectrum.minusThree_order_six_iff
#print axioms CompactDualSpectrum.minusThree_example_403
