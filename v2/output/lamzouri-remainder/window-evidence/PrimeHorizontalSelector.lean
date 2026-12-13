import PrimeEndomorphismP256

/-!
# Obstructions to selecting a horizontal branch on P-256

The horizontal correspondence has two residual abscissas over the algebraic
closure, counted with multiplicity. Some rational points have no rational
residual branch. Even on the locus of three distinct rational abscissas,
no additive map on the entire point group can choose a residual abscissa
at every input. This remains true if the output ordinate sign is arbitrary.
-/

namespace CompactDualSpectrum.GridComparison.P256

open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- A valid P-256 abscissa for which neither of the two other horizontal
intersections is rational. -/
theorem eight_no_sibling :
    (∃ y : F, E.Nonsingular 8 y) ∧ ∀ u : F, u^2 + 8*u + 8^2 - 3 ≠ 0 := by
  refine ⟨⟨_, point_eight⟩, ?_⟩
  intro u h
  have hJ : jacobiSym (-180) pR = -1 := by unfold pR; norm_num
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨2*u + 8, ?_⟩
  rw [Int.cast_neg, Int.cast_ofNat]
  linear_combination -4 * h

/-- Away from the critical abscissas and the repeated residual root, the
horizontal cubic has three distinct rational roots exactly when its
residual discriminant is a square. -/
def HorizontalSplit (x : F) : Prop :=
  x^2 ≠ 1 ∧ ∃ s : F, s ≠ 0 ∧ s^2 = 3 * (4 - x^2)

/-- The rule may choose either residual root separately on every input.
There is no requirement that the ordinate be preserved. -/
def SelectsHorizontalX (φ : E.Point → E.Point) : Prop :=
  ∀ (x y : F) (h : E.Nonsingular x y), HorizontalSplit x →
    ∃ (u w : F) (hu : E.Nonsingular u w),
      φ (Point.some x y h) = Point.some u w hu ∧ u^2 + x*u + x^2 - 3 = 0

theorem generator_and_double_split : HorizontalSplit xR ∧ HorizontalSplit x2R := by
  refine ⟨⟨by decide +kernel,
     24271023800757396888170476516022570470950253507588608681433166631223216166949, ?_⟩,
    ⟨by decide +kernel,
     22659760392687652309377760885058161990507103013488439939665165244615320188844, ?_⟩⟩
  all_goals decide +kernel

private theorem nonvertical (x : F) {y : F} (hy : 2*y ≠ 0) :
    y ≠ E.negY x y := by
  rw [← sub_ne_zero, negY]
  simpa only [E, minusThreeCurve, zero_mul, sub_zero, sub_neg_eq_add, ← two_mul] using hy

set_option maxHeartbeats 1000000 in
private theorem generator_sum (h : E.Nonsingular xR yR) (h₂ : E.Nonsingular x2R y2R) :
    Point.some (xR : F) (yR : F) h + Point.some (xR : F) (yR : F) h =
      Point.some (x2R : F) (y2R : F) h₂ := by
  have hy : (2*yR : F) ≠ 0 := by decide +kernel
  have hs : E.slope xR xR yR yR = (slopeR : F) := by
    rw [minusThree_slope _ _ hy, div_eq_iff hy]
    linear_combination -p256_tangent.2.1
  rw [Point.add_self_of_Y_ne (nonvertical _ hy), Point.some.injEq, hs]
  decide +kernel

/-- Since w² = y(G)², doubling either sign gives this abscissa. -/
def doubledSiblingX (u : F) : F :=
  ((3 * u^2 - 3) * (inv2yR : F))^2 - 2*u

set_option maxHeartbeats 1000000 in
private theorem doubled_sibling {u w v z : F} (hu : E.Nonsingular u w)
    (hv : E.Nonsingular v z) (hq : u^2 + (xR : F)*u + (xR : F)^2 - 3 = 0)
    (hd : Point.some u w hu + Point.some u w hu = Point.some v z hv) :
    v = doubledSiblingX u := by
  have hw : w^2 = (yR : F)^2 := by
    have he := (equation_iff ..).mp hu.1
    simp only [E, minusThreeCurve] at he
    linear_combination he - p256_generator_on_curve + (u - xR) * hq
  have hy : (2*yR : F) ≠ 0 := by decide +kernel
  have hn : 2*w ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hy
    rw [mul_pow, ← hw, ← mul_pow, h, zero_pow (by decide)]
  have hs : (E.slope u u w w)^2 = ((3 * u^2 - 3) * (inv2yR : F))^2 := by
    have ht : 3 * (u^2 - 1) / (2 * (yR : F)) = (3 * u^2 - 3) * (inv2yR : F) := by
      rw [div_eq_iff hy]
      linear_combination -(3 * u^2 - 3) * p256_tangent.1
    rw [minusThree_slope _ _ hn, div_pow, mul_pow 2 w, hw,
      ← mul_pow 2 (yR : F), ← div_pow, ht]
  rw [Point.add_self_of_Y_ne (nonvertical _ hn), Point.some.injEq] at hd
  rw [← hd.1, addX, hs, doubledSiblingX]
  simp only [E, minusThreeCurve]
  ring

private def leftRoot : F :=
  45811775858603596945907669106316114899136723698418587440561358611503954692807

private def rightRoot : F :=
  21540752057846200057737192590293544428186470190829978759128191980280738525858

/-- Neither sibling of G doubles to a sibling of 2G. -/
theorem siblings_incompatible {u : F} (hq : u^2 + (xR : F)*u + (xR : F)^2 - 3 = 0) :
    (doubledSiblingX u)^2 + (x2R : F) * doubledSiblingX u + (x2R : F)^2 - 3 ≠ 0 := by
  have hs : leftRoot + rightRoot = -(xR : F) := by decide +kernel
  have hp : leftRoot * rightRoot = (xR : F)^2 - 3 := by decide +kernel
  have hf : (u - leftRoot) * (u - rightRoot) = 0 := by
    linear_combination hq - u * hs + hp
  rcases mul_eq_zero.mp hf with h | h <;> rw [sub_eq_zero.mp h] <;> decide +kernel

/-- No group endomorphism selects a branch even with independent choices of
root and ordinate sign, and even if it is unconstrained off the split locus. -/
theorem no_additive_horizontal_selector (φ : E.Point →+ E.Point) :
    ¬ SelectsHorizontalX φ := by
  intro hφ
  have h : E.Nonsingular xR yR := by rw [nonsingular_iff, equation_iff]; decide +kernel
  have h₂ : E.Nonsingular x2R y2R := by rw [nonsingular_iff, equation_iff]; decide +kernel
  obtain ⟨u, w, hu, hfu, hq⟩ := hφ _ _ h generator_and_double_split.1
  obtain ⟨v, z, hv, hfv, hq₂⟩ := hφ _ _ h₂ generator_and_double_split.2
  have hd := congrArg φ (generator_sum h h₂)
  rw [map_add, hfu, hfv] at hd
  rw [doubled_sibling hu hv hq hd] at hq₂
  exact siblings_incompatible hq hq₂

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.eight_no_sibling
#print axioms CompactDualSpectrum.GridComparison.P256.generator_and_double_split
#print axioms CompactDualSpectrum.GridComparison.P256.siblings_incompatible
#print axioms CompactDualSpectrum.GridComparison.P256.no_additive_horizontal_selector
