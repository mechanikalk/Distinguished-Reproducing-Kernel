import Drk.Papers.NoFreeParameters.CompactKernelChartTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Drk.FPL CompactKernelChartTransition CompactCubicSections KernelJetCarrier

private theorem homogeneous_single (j : Fin 10) (Z : Fin 3 → ℂ) :
    homogeneousCubic (Pi.single j 1) Z =
      Z 0 ^ (3 - firstDegree j - secondDegree j) *
        Z 1 ^ firstDegree j * Z 2 ^ secondDegree j := by
  classical
  unfold homogeneousCubic
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

-- The affine constant section is the homogeneous cubic Z0³. Its other
-- chart expression is y³, so lower affine degree does not remove the cubic
-- transition weight.
example (x : ℂ) :
    homogeneousCubic (Pi.single 0 1) (![1, x, 0] : Fin 3 → ℂ) = 1 ∧
    homogeneousCubic (Pi.single 0 1) (![x, 1, 0] : Fin 3 → ℂ) = x ^ 3 := by
  constructor <;> rw [homogeneous_single] <;> norm_num [firstDegree, secondDegree]

-- A linear affine monomial comes from Z0²Z1 in the same ten-dimensional
-- homogeneous carrier. This checks the normalization used by the transition.
example (Z : Fin 3 → ℂ) :
    homogeneousCubic (Pi.single 1 1) Z = Z 0 ^ 2 * Z 1 := by
  rw [homogeneous_single]
  norm_num [firstDegree, secondDegree]

-- Every actual compact section, with no separately supplied polynomial,
-- obeys the transition and its reciprocal on the overlapping charts.
example (f : sectionSpace) (x : ℂ) (hx : x ≠ 0) :
    (f : (Fin 2 → ℂ) → ℂ) ![x, 0] =
      x ^ 3 * homogeneousSection f ![x⁻¹, 1, 0] ∧
    x ^ 3 * (x⁻¹) ^ 3 = 1 :=
  ⟨section_chart_transition f x hx, transition_inverse x hx⟩

-- Chart inversion does not preserve the BARE scalar coefficient: the
-- calculated cubic transition factors are required, not an optional gauge.
example :
    kernel true 3 (![2, 0] : Fin 2 → ℂ) ![3, 0] = 343 ∧
    kernel true 3 (![(2 : ℂ)⁻¹, 0] : Fin 2 → ℂ) ![(3 : ℂ)⁻¹, 0] = 343 / 216 := by
  constructor <;> norm_num [kernel, overlap, Fin.sum_univ_two, map_ofNat, pow_succ]

-- The literal kernel and its computed transition are checked on overlap;
-- the zero-coordinate point is intentionally excluded from this formula.
example (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    kernel true 3 (![x, 0] : Fin 2 → ℂ) ![y, 0] =
      x ^ 3 * (star y) ^ 3 *
        kernel true 3 (![x⁻¹, 0] : Fin 2 → ℂ) ![y⁻¹, 0] :=
  kernel_chart_transition x y hx hy

-- On the circle the cubic transition has phase 3t; a quarter turn gives
-- -i and a half turn gives -1. These are values, not a topological degree proof.
example :
    (Complex.exp ((Real.pi : ℂ) / 2 * Complex.I)) ^ 3 = -Complex.I ∧
    (Complex.exp ((Real.pi : ℂ) * Complex.I)) ^ 3 = -1 := by
  rw [Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
  norm_num [pow_succ]

#print axioms homogeneousCubic_scale
#print axioms homogeneousCubic_affine
#print axioms homogeneousSection_affine
#print axioms homogeneous_chart_transition
#print axioms section_chart_transition
#print axioms kernel_chart_transition
#print axioms transition_inverse
#print axioms transition_circle
