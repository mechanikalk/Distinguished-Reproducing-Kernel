import PrimeMinusThreeP256
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
# The complex plane cubic with the chosen integer coefficient

This curve is defined in characteristic zero by lifting the coefficient
to its specified integer representative. Its line at infinity meets it
only at [0 : 1 : 0]. The chart Y ≠ 0 contains that point, but misses
an affine point whose ordinate is zero.
-/

noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison

def cubic (X Y Z : ℂ) : ℂ := Y^2*Z - X^3 + 3*X*Z^2 - (bR : ℂ)*Z^3

theorem cubic_scale (t X Y Z : ℂ) :
    cubic (t*X) (t*Y) (t*Z) = t^3 * cubic X Y Z := by
  unfold cubic
  ring

def cubicX (X _Y Z : ℂ) : ℂ := -3*X^2 + 3*Z^2
def cubicY (_X Y Z : ℂ) : ℂ := 2*Y*Z
def cubicZ (X Y Z : ℂ) : ℂ := Y^2 + 6*X*Z - 3*(bR : ℂ)*Z^2

/-- The three expressions used in the smoothness test are actual partial derivatives. -/
theorem cubic_partials (X Y Z : ℂ) :
    HasDerivAt (fun t => cubic t Y Z) (cubicX X Y Z) X ∧
    HasDerivAt (fun t => cubic X t Z) (cubicY X Y Z) Y ∧
    HasDerivAt (fun t => cubic X Y t) (cubicZ X Y Z) Z := by
  refine ⟨?_, ?_, ?_⟩
  · have hd := (((hasDerivAt_id' X).fun_pow 3).const_sub (Y^2*Z)).add
      (((hasDerivAt_id' X).const_mul 3).mul_const (Z^2))
    convert hd.sub_const ((bR : ℂ)*Z^3) using 1
    unfold cubicX
    norm_num
  · have hd := (((hasDerivAt_id' Y).fun_pow 2).mul_const Z).sub_const (X^3)
    convert (hd.add_const (3*X*Z^2)).sub_const ((bR : ℂ)*Z^3) using 1
    simp [cubicY]
  · have hd := (((hasDerivAt_id' Z).const_mul (Y^2)).sub_const (X^3)).add
      (((hasDerivAt_id' Z).fun_pow 2).const_mul (3*X))
    convert hd.sub (((hasDerivAt_id' Z).fun_pow 3).const_mul (bR : ℂ)) using 1
    unfold cubicZ
    norm_num
    ring

theorem cubic_infinity_iff (X Y : ℂ) : cubic X Y 0 = 0 ↔ X = 0 := by
  simp [cubic]

/-- Vanishing of X alone does not characterize the point at infinity. -/
theorem cubic_finite_x_zero : ∃ Y : ℂ, cubic 0 Y 1 = 0 := by
  obtain ⟨Y, hY⟩ := IsAlgClosed.exists_pow_nat_eq (bR : ℂ) zero_lt_two
  exact ⟨Y, by simp [cubic, hY]⟩

theorem cubic_smooth (X Y Z : ℂ) (h : cubic X Y Z = 0)
    (hne : ¬ (X = 0 ∧ Y = 0 ∧ Z = 0)) :
    cubicX X Y Z ≠ 0 ∨ cubicY X Y Z ≠ 0 ∨ cubicZ X Y Z ≠ 0 := by
  by_contra! hs
  obtain ⟨hx, hy, hz⟩ := hs
  unfold cubicX at hx
  unfold cubicY at hy
  unfold cubicZ at hz
  have hZ : Z ≠ 0 := by
    intro he
    subst Z
    have hX := (cubic_infinity_iff X Y).mp h
    have hY : Y = 0 := by simpa using hz
    exact hne ⟨hX, hY, rfl⟩
  have hY : Y = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hZ)).resolve_left
    (by norm_num)
  have hXZ : X^2 = Z^2 := by linear_combination -hx / 3
  unfold cubic at h
  rw [hY] at h
  have hlin : (2*X - (bR : ℂ)*Z)*Z^2 = 0 := by linear_combination h + X*hXZ
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (pow_ne_zero 2 hZ))
  have hb : (bR : ℂ)^2 = 4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hZ)
    rw [← mul_pow, ← he, mul_pow, hXZ]
    norm_num
  have hb' : (bR : ℂ)^2 ≠ 4 := by exact_mod_cast (by decide +kernel : bR^2 ≠ 4)
  exact hb' hb

/-- A point [X : 0 : 1] which cannot be normalized to Y = 1. -/
theorem cubic_misses_chart : ∃ X : ℂ, cubic X 0 1 = 0 := by
  let p : Polynomial ℂ := Polynomial.X^3 - Polynomial.C 3 * Polynomial.X +
    Polynomial.C (bR : ℂ)
  have hp : p.degree ≠ 0 := by
    intro hd
    have hc : p.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [hd]; norm_num)
    unfold p at hc
    rw [Polynomial.coeff_add, Polynomial.coeff_C] at hc
    norm_num [Polynomial.coeff_X_pow] at hc
  obtain ⟨X, hx⟩ := IsAlgClosed.exists_root p hp
  refine ⟨X, ?_⟩
  simp [p, Polynomial.IsRoot] at hx
  unfold cubic
  linear_combination -hx

#print axioms cubic_scale
#print axioms cubic_partials
#print axioms cubic_infinity_iff
#print axioms cubic_finite_x_zero
#print axioms cubic_smooth
#print axioms cubic_misses_chart

end CompactDualSpectrum.Seventy
