import PrimeSeventyCubic
import PrimeThreeExample
import PrimeMinusThreeTangent
import Mathlib.Data.Real.Sqrt

/-!
# The lifted coordinate chart fails to preserve doubling

Above the finite abscissa zero the two complex ordinates give opposite
points. Their doubles have the same nonintegral abscissa. Thus a map
taking finite output abscissae from natural representatives cannot
intertwine doubling even at this one point, regardless of the sign chosen.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

abbrev complexCurve := minusThreeCurve (bR : ℂ)

def zeroOrdinate : ℂ := (Real.sqrt (bR : ℝ) : ℂ)

theorem zeroOrdinate_sq : zeroOrdinate^2 = (bR : ℂ) := by
  have hb : 0 ≤ (bR : ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ bR)
  rw [zeroOrdinate, ← Complex.ofReal_pow, Real.sq_sqrt hb, Complex.ofReal_intCast]

theorem aboveZero_cubic : cubic 0 zeroOrdinate 1 = 0 := by simp [cubic, zeroOrdinate_sq]

private theorem b_ne : (bR : ℂ) ≠ 0 := by exact_mod_cast (by decide +kernel : bR ≠ 0)

private theorem denominator_ne {y : ℂ} (hy : y^2 = (bR : ℂ)) : 2*y ≠ 0 := by
  apply mul_ne_zero two_ne_zero
  intro he
  exact b_ne (hy.symm.trans (sq_eq_zero_iff.mpr he))

private theorem nonvertical {y : ℂ} (hy : y^2 = (bR : ℂ)) :
    y ≠ complexCurve.negY 0 y := by
  rw [← sub_ne_zero, negY]
  simpa only [complexCurve, minusThreeCurve, zero_mul, sub_zero, sub_neg_eq_add,
    ← two_mul] using denominator_ne hy

theorem aboveZero_nonsingular : complexCurve.Nonsingular 0 zeroOrdinate := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨?_, Or.inr (nonvertical zeroOrdinate_sq)⟩
  simp [complexCurve, minusThreeCurve, zeroOrdinate_sq]

def aboveZero : complexCurve.Point := .some _ _ aboveZero_nonsingular

/-- Both choices of the ordinate have tangent slope squared equal to 9/(4b). -/
theorem twice_abscissa_of_zero (P : complexCurve.Point)
    (h : minusThreeX P = some (0 : ℂ)) :
    minusThreeX ((2 : ℕ) • P) = some (9 / (4 * (bR : ℂ))) := by
  cases P with
  | zero => contradiction
  | some x y hxy =>
    have hx : x = 0 := Option.some.inj h
    subst x
    have hy : y^2 = (bR : ℂ) := by
      simpa [complexCurve, minusThreeCurve] using (equation_iff ..).mp hxy.1
    rw [two_nsmul, Point.add_self_of_Y_ne (nonvertical hy), minusThreeX, Option.some.injEq,
      minusThree_slope _ _ (denominator_ne hy), addX, div_pow, mul_pow (2 : ℂ) y, hy]
    norm_num [complexCurve, minusThreeCurve]

theorem twice_abscissa :
    minusThreeX ((2 : ℕ) • aboveZero) = some (9 / (4 * (bR : ℂ))) :=
  twice_abscissa_of_zero aboveZero rfl

private theorem quotient_not_integer (n : ℤ) : 9 / (4 * (bR : ℂ)) ≠ (n : ℂ) := by
  intro he
  rw [div_eq_iff (mul_ne_zero (by norm_num) b_ne)] at he
  have he' : (9 : ℤ) = n * (4 * bR) := by exact_mod_cast he
  have hdiv : (4 : ℤ) ∣ 9 := ⟨n * bR, by rw [he']; ring⟩
  exact (by decide : ¬ (4 : ℤ) ∣ 9) hdiv

theorem twice_not_integer (n : ℤ) :
    minusThreeX ((2 : ℕ) • aboveZero) ≠ some (n : ℂ) := by
  rw [twice_abscissa, ne_eq, Option.some.injEq]
  exact quotient_not_integer n

theorem twice_not_natural (n : ℕ) :
    minusThreeX ((2 : ℕ) • aboveZero) ≠ some (n : ℂ) := by
  simpa using twice_not_integer n

/-- The obstruction also holds when the lift chooses the other square root. -/
theorem twice_not_lifted_of_zero (L : P256.E.Point → complexCurve.Point)
    (h0 : minusThreeX (L Three.atZero) = some (0 : ℂ))
    (hn : ∀ P, minusThreeX (L P) = none ∨ ∃ n : ℕ, minusThreeX (L P) = some (n : ℂ)) :
    L ((2 : ℕ) • Three.atZero) ≠ (2 : ℕ) • L Three.atZero := by
  intro he
  have h := hn ((2 : ℕ) • Three.atZero)
  rw [he, twice_abscissa_of_zero _ h0] at h
  rcases h with h | ⟨n, h⟩
  · contradiction
  · apply quotient_not_integer n
    simpa using Option.some.inj h

theorem twice_not_lifted (L : P256.E.Point → complexCurve.Point)
    (h0 : L Three.atZero = aboveZero)
    (hn : ∀ P, minusThreeX (L P) = none ∨ ∃ n : ℕ, minusThreeX (L P) = some (n : ℂ)) :
    L ((2 : ℕ) • Three.atZero) ≠ (2 : ℕ) • L Three.atZero :=
  twice_not_lifted_of_zero L (by rw [h0]; rfl) hn

#print axioms aboveZero_cubic
#print axioms aboveZero_nonsingular
#print axioms twice_abscissa
#print axioms twice_not_integer
#print axioms twice_not_natural
#print axioms twice_not_lifted_of_zero
#print axioms twice_not_lifted

end CompactDualSpectrum.Seventy
