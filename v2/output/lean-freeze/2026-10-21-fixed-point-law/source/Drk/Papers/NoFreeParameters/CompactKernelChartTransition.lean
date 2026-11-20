import Drk.Papers.NoFreeParameters.CompactCubicSections
import Mathlib.Analysis.Complex.Exponential

/-!
The actual compact cubic section carrier has a calculated transition on the
projective line with homogeneous coordinates `[Z0:Z1:0]`. Its affine charts
`[1:x:0]` and `[y:1:0]` overlap at `y = x⁻¹`. Homogenizing the already proved
ten-dimensional carrier gives the section relation `f0(x) = x³ f1(x⁻¹)`.
The same multiplier transports the literal compact kernel coefficients.

This determines a nonconstant cubic transition function and its value
`exp(3it)` on the unit circle. It does not formalize projective-space topology,
identify a Chern class or winding number, or prove that this bundle descends
to any quaternionic/octonionic candidate base.
-/

noncomputable section
namespace Drk.FPL.CompactKernelChartTransition

open CompactCubicSections KernelJetCarrier
open scoped BigOperators

/-- Homogenization of ALL ten coefficients of the actual compact cubic carrier. -/
-- Review role: SUPPORT | CompactKernelChartTransition.homogeneousCubic
def homogeneousCubic (c : Fin 10 → ℂ) (Z : Fin 3 → ℂ) : ℂ :=
  ∑ i, c i * (Z 0) ^ (3 - firstDegree i - secondDegree i) *
    (Z 1) ^ firstDegree i * (Z 2) ^ secondDegree i

/-- The polynomial on the homogeneous three-carrier has degree exactly three
in the scaling law, even when its affine expression has lower-degree terms. -/
-- Review role: MAIN | CompactKernelChartTransition.homogeneousCubic_scale
theorem homogeneousCubic_scale (c : Fin 10 → ℂ) (a : ℂ) (Z : Fin 3 → ℂ) :
    homogeneousCubic c (a • Z) = a ^ 3 * homogeneousCubic c Z := by
  simp only [homogeneousCubic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> simp [firstDegree, secondDegree, Pi.smul_apply, smul_eq_mul] <;> ring

/-- On the original affine chart this is precisely the existing synthesis,
not a separately chosen degree-three representation. -/
-- Review role: BRIDGE | CompactKernelChartTransition.homogeneousCubic_affine
theorem homogeneousCubic_affine (c : Fin 10 → ℂ) (z : Fin 2 → ℂ) :
    homogeneousCubic c ![1, z 0, z 1] = synthesis c z := by
  simp only [homogeneousCubic, synthesis_apply, monomial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The homogeneous representative belonging to an actual compact section. -/
-- Review role: SUPPORT | CompactKernelChartTransition.homogeneousSection
def homogeneousSection (f : sectionSpace) : (Fin 3 → ℂ) → ℂ :=
  homogeneousCubic (coordinateEquiv.symm f)

/-- The actual section is recovered on the original affine chart. -/
-- Review role: MAIN | CompactKernelChartTransition.homogeneousSection_affine
theorem homogeneousSection_affine (f : sectionSpace) (z : Fin 2 → ℂ) :
    homogeneousSection f ![1, z 0, z 1] = (f : (Fin 2 → ℂ) → ℂ) z := by
  rw [homogeneousSection, homogeneousCubic_affine]
  have h := congrArg (fun g : sectionSpace => (g : (Fin 2 → ℂ) → ℂ) z)
    (coordinateEquiv.apply_symm_apply f)
  exact h

/-- A degree-three homogeneous function has the cubic overlap multiplier.
The nonzero-coordinate hypothesis is precisely the chart-overlap condition. -/
-- Review role: BRIDGE | CompactKernelChartTransition.homogeneous_chart_transition
theorem homogeneous_chart_transition (P : (Fin 3 → ℂ) → ℂ)
    (hP : ∀ (a : ℂ) (Z : Fin 3 → ℂ), P (a • Z) = a ^ 3 * P Z)
    (x : ℂ) (hx : x ≠ 0) :
    P ![1, x, 0] = x ^ 3 * P ![x⁻¹, 1, 0] := by
  rw [← hP]
  congr 1
  funext i
  fin_cases i <;> simp [hx]

/-- Every section of the full compact kernel carrier obeys the same transition.
The second chart expression is obtained by evaluating its homogeneous section. -/
-- Review role: MAIN | CompactKernelChartTransition.section_chart_transition
theorem section_chart_transition (f : sectionSpace) (x : ℂ) (hx : x ≠ 0) :
    (f : (Fin 2 → ℂ) → ℂ) ![x, 0] =
      x ^ 3 * homogeneousSection f ![x⁻¹, 1, 0] := by
  have h := homogeneous_chart_transition (homogeneousSection f)
    (homogeneousCubic_scale (coordinateEquiv.symm f)) x hx
  rw [← homogeneousSection_affine f (![x, 0] : Fin 2 → ℂ)]
  exact h

/-- The literal compact cubic kernel has the corresponding two-chart law,
with the conjugated multiplier on its second argument. -/
-- Review role: MAIN | CompactKernelChartTransition.kernel_chart_transition
theorem kernel_chart_transition (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    kernel true 3 (![x, 0] : Fin 2 → ℂ) ![y, 0] =
      x ^ 3 * (star y) ^ 3 *
        kernel true 3 (![x⁻¹, 0] : Fin 2 → ℂ) ![y⁻¹, 0] := by
  have hsy : star y ≠ 0 := star_ne_zero.mpr hy
  simp only [kernel, ite_true, overlap, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, mul_zero, add_zero, star_inv₀]
  field_simp
  ring

/-- Applying the two overlap transitions in succession gives the identity. -/
-- Review role: MAIN | CompactKernelChartTransition.transition_inverse
theorem transition_inverse (x : ℂ) (hx : x ≠ 0) : x ^ 3 * (x⁻¹) ^ 3 = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]

/-- The calculated overlap multiplier on the unit circle has phase `3t`.
This is an exact exponential identity, not yet a winding-number theorem. -/
-- Review role: MAIN | CompactKernelChartTransition.transition_circle
theorem transition_circle (t : ℝ) :
    (Complex.exp ((t : ℂ) * Complex.I)) ^ 3 =
      Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end Drk.FPL.CompactKernelChartTransition
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
