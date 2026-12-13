import PrimeTransportProjective
import PrimeTransportCard

/-!
# Negation in the packed 3-adic chart

A matrix fixing infinity acts affinely on the remaining directions.
Exchanging a distinct pair of finite coordinates forces the affine slope
to be minus one, hence every exchanged pair has the same sum. In this
chart the sum varies with the abscissa.
-/

namespace CompactDualSpectrum.Transport

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.GridComparison.P256
open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

private theorem finite_second (P : E.Point) (hp : P ≠ 0) : (direction P).2 = 1 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => rfl

/-- The packed coordinates of opposite points sum to `2*x.val + pR^2`. -/
theorem packed_neg_sum {x y : F} (h : E.Nonsingular x y) :
    (direction (Point.some x y h)).1 + (direction (-Point.some x y h)).1 =
      ((2 * x.val + pR ^ 2 : ℕ) : ℚ_[3]) := by
  have hy : y ≠ 0 := by
    rintro rfl
    apply Point.some_ne_zero h
    apply no_two_torsion
    rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
    simp [negY, E, minusThreeCurve]
  have hsum : y.val + (-y).val = pR := by
    rw [ZMod.neg_val, if_neg hy, Nat.add_sub_of_le y.val_le]
  change ((x.val + pR * y.val : ℕ) : ℚ_[3]) +
    ((x.val + pR * (E.negY x y).val : ℕ) : ℚ_[3]) = _
  have hn : E.negY x y = -y := by simp [negY, E, minusThreeCurve]
  rw [hn, ← Nat.cast_add, Nat.cast_inj]
  calc
    x.val + pR * y.val + (x.val + pR * (-y).val) =
        2 * x.val + pR * (y.val + (-y).val) := by ring
    _ = 2 * x.val + pR ^ 2 := by rw [hsum, sq]

/-- The fixed packed chart rules out even a singular matrix for negation.
The scaling factor is allowed to depend on the point. -/
theorem packed_no_neg (a b c d : ℚ_[3]) :
    ¬ ∀ P : E.Point, ∃ t : ℚ_[3], t ≠ 0 ∧
      (direction (-P)).1 = t * (a * (direction P).1 + b * (direction P).2) ∧
      (direction (-P)).2 = t * (c * (direction P).1 + d * (direction P).2) := by
  intro step
  obtain ⟨t, ht, _, hz⟩ := step 0
  simp only [neg_zero, direction, Function.comp_apply, curveCode_zero, ray, mul_one, mul_zero,
    add_zero] at hz
  have hc := (mul_eq_zero.mp hz.symm).resolve_left ht
  subst c
  have affine (P : E.Point) (hp : P ≠ 0) :
      d ≠ 0 ∧ d * (direction (-P)).1 = a * (direction P).1 + b := by
    obtain ⟨u, _, hx, hy⟩ := step P
    rw [finite_second P hp, mul_one] at hx
    rw [finite_second (-P) (neg_ne_zero.mpr hp), finite_second P hp, zero_mul, zero_add,
      mul_one] at hy
    refine ⟨right_ne_zero_of_mul_eq_one hy.symm, ?_⟩
    rw [hx, ← mul_assoc, mul_comm d u, ← hy, one_mul]
  have hg : basePoint ≠ 0 := Point.some_ne_zero basePoint_nonsingular
  have hpair : (direction basePoint).1 ≠ (direction (-basePoint)).1 := by
    intro he
    apply hg
    apply no_two_torsion
    rw [two_nsmul, add_eq_zero_iff_eq_neg]
    apply direction_injective
    exact Prod.ext he ((finite_second _ hg).trans (finite_second _ (neg_ne_zero.mpr hg)).symm)
  obtain ⟨hd, hf⟩ := affine basePoint hg
  have hr := (affine (-basePoint) (neg_ne_zero.mpr hg)).2
  rw [neg_neg] at hr
  have ha : a + d = 0 := by
    apply (mul_eq_zero.mp (show (a+d) * ((direction basePoint).1 -
      (direction (-basePoint)).1) = 0 by linear_combination hr - hf)).resolve_right
    exact sub_ne_zero.mpr hpair
  have sum (P : E.Point) (hp : P ≠ 0) :
      d * ((direction P).1 + (direction (-P)).1) = b := by
    rw [mul_add, (affine P hp).2, eq_neg_of_add_eq_zero_left ha]
    ring
  have he := mul_left_cancel₀ hd
    ((sum basePoint hg).trans (sum _ (Point.some_ne_zero point_eight)).symm)
  rw [basePoint, packed_neg_sum basePoint_nonsingular, packed_neg_sum point_eight,
    Nat.cast_inj] at he
  exact (by decide +kernel : 2 * (xR : F).val + pR ^ 2 ≠ 2 * (8 : F).val + pR ^ 2) he

#print axioms packed_neg_sum
#print axioms packed_no_neg

end CompactDualSpectrum.Transport
