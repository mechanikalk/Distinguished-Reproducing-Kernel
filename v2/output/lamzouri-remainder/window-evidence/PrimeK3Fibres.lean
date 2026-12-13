import PrimeK3Return

/-!
# Rational directions and the two-step map for the actual P-256 point type

The singular-slope polynomial is 27 times the third division polynomial
at m²/3. A root reconstructs a nonzero point killed by 3. In particular
the exclusion of all rational roots uses only the published card, without
the primality of the group order.
-/

namespace CompactDualSpectrum.GridComparison.P256.K3

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

def badSlope (b m : K) : K := m^8 - 54*m^4 + 108*b*m^2 - 243

theorem badSlope_division {m x : K} (b : K) (hx : 3*x = m^2) :
    badSlope b m = 27*(3*x^4 - 18*x^2 + 12*b*x - 9) := by
  unfold badSlope
  linear_combination -((3*x)^3 + m^2*(3*x)^2 + m^4*(3*x) + m^6
    - 54*(3*x+m^2) + 108*b) * hx

variable [DecidableEq K]

/-- A triple intersection with a nonvertical tangent gives an actual
3-torsion point, using the group law of Mathlib. -/
theorem flex_triple {b m x y : K} (hp : (minusThreeCurve b).Nonsingular x y)
    (hx : 3*x = m^2) (hy : 3*(x^2-1) = m*(2*y)) :
    (3 : ℕ) • Point.some x y hp = 0 := by
  have hn : y ≠ (minusThreeCurve b).negY x y := by
    intro he
    have hd := ((nonsingular_iff ..).mp hp).2.resolve_right (not_not.mpr he)
    simp only [minusThreeCurve, negY] at he hd
    apply hd
    linear_combination -hy - m * he
  have h2 : 2*y ≠ 0 := by
    rwa [← sub_ne_zero, negY, show (minusThreeCurve b).a₁ = 0 from rfl,
      show (minusThreeCurve b).a₃ = 0 from rfl, zero_mul, sub_zero, sub_zero,
      sub_neg_eq_add, ← two_mul] at hn
  have hs : (minusThreeCurve b).slope x x y y = m := by
    rw [minusThree_slope b x h2, div_eq_iff h2]
    exact hy
  have hd : Point.some x y hp + Point.some x y hp = -Point.some x y hp := by
    rw [Point.add_self_of_Y_ne hn, Point.neg_some, Point.some.injEq]
    constructor
    · rw [hs, addX]
      simp only [minusThreeCurve]
      linear_combination -hx
    · rw [hs, addY, negAddY, addX, negY, negY]
      simp only [minusThreeCurve]
      linear_combination m * hx
  rw [show (3 : ℕ) = 2+1 by rfl, add_smul, two_nsmul, one_smul, hd, neg_add_cancel]

theorem badSlope_torsion {b m : K} (hΔ : (minusThreeCurve b).Δ ≠ 0)
    (h3 : (3:K) ≠ 0) (h6 : (6:K) ≠ 0) (hm : m ≠ 0) (h : badSlope b m = 0) :
    ∃ P : (minusThreeCurve b).Point, P ≠ 0 ∧ (3 : ℕ) • P = 0 := by
  let x := m^2 / 3
  let y := (m^4-9) / (6*m)
  have hx : 3*x = m^2 := mul_div_cancel₀ _ h3
  have hy : 6*m*y = m^4-9 := mul_div_cancel₀ _ (mul_ne_zero h6 hm)
  have ht : 3*(x^2-1) = m*(2*y) := by
    apply mul_left_cancel₀ h3
    linear_combination (3*x+m^2)*hx - hy
  have he : y^2 - (x^3-3*x+b) = 0 := by
    apply (mul_eq_zero.mp (show 3*(6*m)^2 * (y^2-(x^3-3*x+b)) = 0 from ?_)).resolve_left
      (mul_ne_zero h3 (pow_ne_zero 2 (mul_ne_zero h6 hm)))
    rw [show 3*(6*m)^2 * (y^2-(x^3-3*x+b)) =
      3*(6*m*y)^2 - 4*m^2*((3*x)^3 - 27*(3*x) + 27*b) by ring, hx, hy]
    unfold badSlope at h
    linear_combination -h
  have hp : (minusThreeCurve b).Nonsingular x y := by
    rw [← equation_iff_nonsingular_of_Δ_ne_zero hΔ, equation_iff]
    simp only [minusThreeCurve]
    linear_combination he
  exact ⟨Point.some x y hp, Point.some_ne_zero hp, flex_triple hp hx ht⟩

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem p256_no_bad_slope (hc : Nat.card E.Point = nR) (m : F) :
    badSlope (bR : F) m ≠ 0 := by
  intro h
  by_cases hm : m = 0
  · subst m
    exact (by decide +kernel : badSlope (bR : F) 0 ≠ 0) h
  have hΔ : E.Δ ≠ 0 := by rw [E, minusThree_discriminant]; decide +kernel
  obtain ⟨P,hP,hk⟩ := badSlope_torsion hΔ (by decide +kernel) (by decide +kernel) hm h
  exact hP ((k3_three_bijective hc).injective (by simpa using hk))

/-- The actual endomorphism recovered after two steps. -/
def returnEnd : E.Point →+ E.Point where
  toFun P := (-3 : ℤ) • P
  map_zero' := by abel
  map_add' P Q := by abel

theorem p256_return (P Q : E.Point) :
    step (step (axis P)) = axis Q ↔ Q = returnEnd P := axis_return P Q

theorem p256_return_not_cubic (G : E.Point) (ho : addOrderOf G = nR) :
    returnEnd (returnEnd (returnEnd G)) ≠ G := by
  intro he
  change (-3:ℤ) • ((-3:ℤ) • ((-3:ℤ) • G)) = G at he
  have hk : (-28:ℤ) • G = 0 := by
    rw [show (-28:ℤ) = -3 * (-3 * -3) - 1 by decide, sub_smul,
      mul_smul, mul_smul, one_smul, he, sub_self]
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
  rw [ho] at hd
  exact (by decide +kernel : ¬(nR:ℤ) ∣ -28) hd

end CompactDualSpectrum.GridComparison.P256.K3

#print axioms CompactDualSpectrum.GridComparison.P256.K3.badSlope_division
#print axioms CompactDualSpectrum.GridComparison.P256.K3.flex_triple
#print axioms CompactDualSpectrum.GridComparison.P256.K3.badSlope_torsion
#print axioms CompactDualSpectrum.GridComparison.P256.K3.p256_no_bad_slope
#print axioms CompactDualSpectrum.GridComparison.P256.K3.p256_return
#print axioms CompactDualSpectrum.GridComparison.P256.K3.p256_return_not_cubic
