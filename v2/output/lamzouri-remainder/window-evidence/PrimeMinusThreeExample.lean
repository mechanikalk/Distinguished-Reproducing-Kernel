import PrimeMinusThreePreimage

/-!
# Two halves of a critical point over the field of seven elements

On y² = x³ − 3x + 4, both (0,2) and (5,4) double to (1,4).
The two halves differ by a point of order two. Their quadratic harmonics
are distinct even though both the doubled point and the curve are fixed.
-/

namespace CompactDualSpectrum

open WeierstrassCurve.Affine

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The full values of the two quadratic harmonics, the common double
and the orders of the three points, computed in the affine group. -/
theorem minusThree_example_seven :
    (minusThreeCurve (4 : ZMod 7)).Δ ≠ 0 ∧
    (0 : ZMod 7) ^ 2 - 2 = 5 ∧ (5 : ZMod 7) ^ 2 - 2 = 2 ∧
    (0 : ZMod 7) ^ 2 - 2 ≠ (5 : ZMod 7) ^ 2 - 2 ∧
    ∃ (hG : (minusThreeCurve (4 : ZMod 7)).Nonsingular 0 2)
      (hG' : (minusThreeCurve (4 : ZMod 7)).Nonsingular 5 4)
      (hP : (minusThreeCurve (4 : ZMod 7)).Nonsingular 1 4)
      (hT : (minusThreeCurve (4 : ZMod 7)).Nonsingular 4 0),
      let G := Point.some 0 2 hG
      let G' := Point.some 5 4 hG'
      let P := Point.some 1 4 hP
      let T := Point.some 4 0 hT
      (2 : ℕ) • G = P ∧ (2 : ℕ) • G' = P ∧ G - G' = T ∧
      addOrderOf G = 10 ∧ addOrderOf G' = 5 ∧ addOrderOf P = 5 ∧ addOrderOf T = 2 := by
  rw [minusThree_discriminant]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hG : (minusThreeCurve (4 : ZMod 7)).Nonsingular 0 2 := by
    rw [nonsingular_iff, equation_iff]
    decide
  have hG' : (minusThreeCurve (4 : ZMod 7)).Nonsingular 5 4 := by
    rw [nonsingular_iff, equation_iff]
    decide
  have hP : (minusThreeCurve (4 : ZMod 7)).Nonsingular 1 4 :=
    minusThree_nonsingular (by decide) (by decide) (by decide)
  have hT : (minusThreeCurve (4 : ZMod 7)).Nonsingular 4 0 := by
    rw [nonsingular_iff, equation_iff]
    decide
  refine ⟨hG, hG', hP, hT, ?_⟩
  let G := Point.some 0 2 hG
  let G' := Point.some 5 4 hG'
  let P := Point.some 1 4 hP
  let T := Point.some 4 0 hT
  have hd : (2 : ℕ) • G = P := by
    rw [two_nsmul, Point.add_self_of_Y_ne (by decide), Point.some.injEq]
    decide
  have hd' : (2 : ℕ) • G' = P := by
    rw [two_nsmul, Point.add_self_of_Y_ne (by decide), Point.some.injEq]
    decide
  have hdiff : G - G' = T := by
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne (by decide), Point.some.injEq]
    decide
  have hp5 : addOrderOf P = 5 :=
    (minusThree_order_five_iff hP (by decide) (by decide) (by decide)).mpr (by decide)
  have ht2 : addOrderOf T = 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    apply addOrderOf_eq_prime _ (Point.some_ne_zero hT)
    rw [two_nsmul, Point.add_self_of_Y_eq (by decide)]
  have hG'5 : addOrderOf G' = 5 := by
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply addOrderOf_eq_prime _ (Point.some_ne_zero hG')
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, succ_nsmul, mul_smul, hd', two_nsmul,
      Point.add_self_of_Y_ne (by decide), Point.add_of_Y_eq (by decide) (by decide)]
  have hG10 : addOrderOf G = 10 := by
    have horder := (double_addOrderOf_iff G 5).mp (hd ▸ hp5)
    rcases horder with ⟨_, h5⟩ | h10
    · have hzero : (5 : ℕ) • T = 0 := by
        rw [← hdiff, nsmul_sub, ← h5, addOrderOf_nsmul_eq_zero, h5, ← hG'5,
          addOrderOf_nsmul_eq_zero, sub_zero]
      have hdiv := addOrderOf_dvd_of_nsmul_eq_zero hzero
      rw [ht2] at hdiv
      exact False.elim ((by decide : ¬ 2 ∣ 5) hdiv)
    · exact h10
  exact ⟨hd, hd', hdiff, hG10, hG'5, hp5, ht2⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.minusThree_example_seven
