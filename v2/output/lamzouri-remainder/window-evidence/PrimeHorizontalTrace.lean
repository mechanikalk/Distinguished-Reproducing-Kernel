import PrimeEndomorphismP256

/-!
# The horizontal correspondence on y² = x³ − 3x + b

For a fixed point (x,y), the two other intersections with the horizontal
line Y = y have abscissas u and v satisfying u² + xu + x² − 3 = 0 and
x + u + v = 0. The sum of the two points is negation on the original
elliptic curve. Repeated intersections are counted with multiplicity.
-/

namespace CompactDualSpectrum

open WeierstrassCurve.Affine

variable {K : Type*} [Field K] {b x y u v s : K}

/-- The quadratic relation preserves the ordinate. -/
theorem horizontal_member (hΔ : (minusThreeCurve b).Δ ≠ 0)
    (h : (minusThreeCurve b).Nonsingular x y) (hq : u^2 + x*u + x^2 - 3 = 0) :
    (minusThreeCurve b).Nonsingular u y := by
  have he := (equation_iff ..).mp h.1
  rw [← equation_iff_nonsingular_of_Δ_ne_zero hΔ, equation_iff]
  simp only [minusThreeCurve] at he ⊢
  linear_combination he + (x-u) * hq

variable [DecidableEq K]

/-- For distinct abscissas this is a chord. For a repeated root, the same
quadratic relation forces the slope of the tangent to vanish. -/
private theorem horizontal_add (h : (minusThreeCurve b).Nonsingular x y)
    (hu : (minusThreeCurve b).Nonsingular u y) (hv : (minusThreeCurve b).Nonsingular v y)
    (hq : v^2 + u*v + u^2 - 3 = 0) (hs : x + u + v = 0) :
    Point.some u y hu + Point.some v y hv = -Point.some x y h := by
  have hn : ¬ (u = v ∧ y = (minusThreeCurve b).negY v y) := by
    rintro ⟨rfl, hy⟩
    have hd := ((nonsingular_iff ..).mp hu).2.resolve_right (not_not.mpr hy)
    apply hd
    simp only [minusThreeCurve]
    linear_combination -hq
  have hslope : (minusThreeCurve b).slope u v y y = 0 := by
    by_cases he : u = v
    · subst v
      rw [slope_of_Y_ne rfl (fun hy => hn ⟨rfl, hy⟩)]
      have hd : 3 * u^2 + 2 * (minusThreeCurve b).a₂ * u + (minusThreeCurve b).a₄ -
          (minusThreeCurve b).a₁ * y = 0 := by
        simp only [minusThreeCurve]
        linear_combination hq
      rw [hd, zero_div]
    · rw [slope_of_X_ne he, sub_self, zero_div]
  rw [Point.add_some hn, Point.neg_some, Point.some.injEq]
  constructor
  · rw [hslope, addX]
    simp only [minusThreeCurve]
    linear_combination -hs
  · rw [hslope, addY, negAddY, negY, negY]
    simp [minusThreeCurve]

/-- The sum of the two branches in the elliptic curve group is [−1]. -/
theorem horizontal_trace (hΔ : (minusThreeCurve b).Δ ≠ 0)
    (h : (minusThreeCurve b).Nonsingular x y)
    (hq : u^2 + x*u + x^2 - 3 = 0) (hs : x + u + v = 0) :
    ∃ hu : (minusThreeCurve b).Nonsingular u y, ∃ hv : (minusThreeCurve b).Nonsingular v y,
      Point.some u y hu + Point.some v y hv = -Point.some x y h := by
  have hu := horizontal_member hΔ h hq
  have hvq : v^2 + u*v + u^2 - 3 = 0 := by
    linear_combination hq + (v-x) * hs
  have hv := horizontal_member hΔ hu hvq
  exact ⟨hu, hv, horizontal_add h hu hv hvq hs⟩

/-- Explicit roots of the residual quadratic give the same trace, whichever
square root of the discriminant was chosen. -/
theorem horizontal_trace_sqrt (hΔ : (minusThreeCurve b).Δ ≠ 0)
    (h : (minusThreeCurve b).Nonsingular x y)
    (h2 : (2 : K) ≠ 0) (hs : s^2 = 3 * (4 - x^2)) :
    ∃ hu : (minusThreeCurve b).Nonsingular ((-x+s)/2) y,
    ∃ hv : (minusThreeCurve b).Nonsingular ((-x-s)/2) y,
      Point.some ((-x+s)/2) y hu + Point.some ((-x-s)/2) y hv = -Point.some x y h := by
  apply horizontal_trace hΔ h
  · field_simp
    linear_combination hs
  · field_simp
    ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.horizontal_member
#print axioms CompactDualSpectrum.horizontal_trace
#print axioms CompactDualSpectrum.horizontal_trace_sqrt
