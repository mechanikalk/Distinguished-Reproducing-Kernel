import PrimeSeventyBall
import PrimeSeventyTangent

/-!
# The finite placement as points of the complex Weierstrass curve

The real ordinate used in the ball gives a nonsingular complex point
over every lifted abscissa. The resulting injection preserves the
identity and negation. At the finite point above zero the tangent
calculation gives a failure of compatibility with doubling.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem lift_nonsingular (P : P256.E.Point) (hp : P ≠ 0) :
    complexCurve.Nonsingular (abscissa P) (ordinate P) := by
  have hr : (ordinate P : ℂ)^2 =
      (abscissa P : ℂ)^3 - 3 * (abscissa P : ℂ) + bR := by
    have hh := congrArg Complex.ofReal (ordinate_sq P hp)
    simpa only [rad, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_ofNat]
      using hh
  rw [nonsingular_iff, equation_iff]
  refine ⟨?_, Or.inr ?_⟩
  · simp only [complexCurve, minusThreeCurve, zero_mul, add_zero, neg_mul, hr,
      sub_eq_add_neg]
  · rw [← sub_ne_zero]
    simpa only [complexCurve, minusThreeCurve, zero_mul, sub_zero, sub_neg_eq_add, ← two_mul]
      using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr (ordinate_ne hp))

def lift (P : P256.E.Point) : complexCurve.Point :=
  if hp : P = 0 then 0
  else Point.some (abscissa P : ℂ) (ordinate P : ℂ) (lift_nonsingular P hp)

theorem lift_zero : lift 0 = 0 := by simp [lift]

theorem lift_some (P : P256.E.Point) (hp : P ≠ 0) :
    lift P = Point.some (abscissa P : ℂ) (ordinate P : ℂ) (lift_nonsingular P hp) :=
  dif_neg hp

theorem lift_neg (P : P256.E.Point) : lift (-P) = -lift P := by
  by_cases hp : P = 0
  · simp [hp, lift_zero]
  rw [lift_some _ (neg_ne_zero.mpr hp), lift_some _ hp, Point.neg_some, Point.some.injEq]
  rw [abscissa_neg P, ordinate_neg P]
  simp [negY, complexCurve, minusThreeCurve]

theorem lift_injective : Function.Injective lift := by
  intro P Q he
  by_cases hp : P = 0
  · subst P
    by_contra hq
    rw [lift_zero, lift_some _ (Ne.symm hq)] at he
    exact Point.some_ne_zero _ he.symm
  by_cases hq : Q = 0
  · rw [lift_some _ hp, hq, lift_zero] at he
    exact (Point.some_ne_zero _ he).elim
  rw [lift_some _ hp, lift_some _ hq, Point.some.injEq] at he
  have hx : abscissa P = abscissa Q := Nat.cast_injective he.1
  have hy : ordinate P = ordinate Q := Complex.ofReal_injective he.2
  apply placement_injective
  rw [placement, placement, hx, hy]

/-- This particular input chooses the positive square root above zero. -/
theorem lift_atZero : lift Three.atZero = aboveZero := by
  have hp : Three.atZero ≠ 0 := Point.some_ne_zero Three.on_zero
  have hx : abscissa Three.atZero = 0 := by decide +kernel
  have hs : Direct.signed 2 (Direct.raw Three.atZero) = 1 := by decide +kernel
  have ha : Direct.amplitude 2 0 = 1 := by decide +kernel
  rw [lift_some _ hp, aboveZero, Point.some.injEq]
  simp [ordinate, hx, hs, ha, rad, zeroOrdinate]

theorem lift_fails_double :
    lift ((2 : ℕ) • Three.atZero) ≠ (2 : ℕ) • lift Three.atZero := by
  apply twice_not_lifted_of_zero lift
  · rw [lift_atZero]
    rfl
  · intro P
    by_cases hp : P = 0
    · left
      rw [hp, lift_zero]
      rfl
    · right
      exact ⟨abscissa P, by rw [lift_some _ hp]; rfl⟩

#print axioms lift_nonsingular
#print axioms lift_zero
#print axioms lift_some
#print axioms lift_neg
#print axioms lift_injective
#print axioms lift_atZero
#print axioms lift_fails_double

end CompactDualSpectrum.Seventy
