import PrimeEndomorphismP256
import Mathlib.Data.Fintype.Option

/-!
# A P-256 witness for the period obstruction

The relation `4G = G` would force `2G = -G`. One tangent calculation
rules that out using only the abscissa. No group order is required.
-/

namespace CompactDualSpectrum.Transport

open CompactDualSpectrum.GridComparison
open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem basePoint_nonsingular : P256.E.Nonsingular xR yR := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- The point with the supplied P-256 base coordinates. -/
def basePoint : P256.E.Point := .some xR yR basePoint_nonsingular

/-- The abscissa of the double obtained from Mathlib's point addition. -/
theorem double_x : minusThreeX ((2 : ℕ) • basePoint) = some (x2R : P256.F) := by
  have hy : (2 : P256.F) * yR ≠ 0 := by decide +kernel
  have hn : (yR : P256.F) ≠ P256.E.negY xR yR := by decide +kernel
  have hs : P256.E.slope xR xR yR yR = slopeR := by
    rw [minusThree_slope _ _ hy, div_eq_iff hy]
    decide +kernel
  rw [two_nsmul, basePoint, Point.add_self_of_Y_ne hn, minusThreeX, Option.some.injEq, hs, addX]
  decide +kernel

theorem four_ne : (4 : ℕ) • basePoint ≠ basePoint := by
  intro he
  have h₃ : (3 : ℕ) • basePoint = 0 := by
    apply add_right_cancel (b := basePoint)
    rw [zero_add, ← succ_nsmul]
    exact he
  have h₂ : (2 : ℕ) • basePoint = -basePoint := by
    rw [← add_eq_zero_iff_eq_neg, ← succ_nsmul]
    exact h₃
  have hx := double_x
  rw [h₂, basePoint, Point.neg_some, minusThreeX, Option.some.injEq] at hx
  exact (by decide +kernel : (xR : P256.F) ≠ x2R) hx

theorem finite_curve : Finite P256.E.Point := by
  let S := {xy : P256.F × P256.F // P256.E.Nonsingular xy.1 xy.2}
  letI : Finite (WithZero S) := inferInstanceAs (Finite (Option S))
  exact Finite.of_injective _ P256.E.nonsingularPointEquiv.injective

#print axioms basePoint_nonsingular
#print axioms double_x
#print axioms four_ne
#print axioms finite_curve

end CompactDualSpectrum.Transport
