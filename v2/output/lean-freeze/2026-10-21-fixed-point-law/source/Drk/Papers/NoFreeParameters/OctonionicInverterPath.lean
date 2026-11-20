import Drk.Papers.NoFreeParameters.OctonionicCompactPhaseAudit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
A calculated continuous path from the identity to the previously tested
Fano inverter. The path fixes the associative subalgebra with imaginary
basis e1,e2,e4 and rotates its four-dimensional orthogonal complement.
Every member preserves the actual Euclidean pairing and the full octonion
product, rather than merely providing a path of arbitrary orthogonal maps.

The reference four-dimensional REAL slice is preserved, but its complex
structure is changed at intermediate parameters. Thus this path can constrain
transport on a common full candidate carrier; it does not prove that the
holomorphic ten-dimensional section space is invariant along the path.
That further conclusion would follow from calculated covariance of the same
restricted kernel sections; real-slice preservation alone does not give it. No candidate kernel restriction, scalar fiber,
or reproductive transport identification is supplied here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicInverterPath

open OctonionicBoundaryObstruction OctonionicCompactPhaseAudit

/-- Two coordinated Fano-plane rotations with the SAME orientation. -/
-- Review role: SUPPORT | OctonionicInverterPath.vertical
def vertical (t : ℝ) : Vertical ≃ₗ[ℝ] Vertical where
  toFun v := ![Real.cos t * v 0 + Real.sin t * v 3, v 1, v 2,
    Real.cos t * v 3 - Real.sin t * v 0, v 4,
    Real.cos t * v 5 + Real.sin t * v 6,
    Real.cos t * v 6 - Real.sin t * v 5]
  invFun v := ![Real.cos t * v 0 - Real.sin t * v 3, v 1, v 2,
    Real.cos t * v 3 + Real.sin t * v 0, v 4,
    Real.cos t * v 5 - Real.sin t * v 6,
    Real.cos t * v 6 + Real.sin t * v 5]
  left_inv v := by
    funext i
    fin_cases i <;> simp
    · linear_combination v 0 * Real.cos_sq_add_sin_sq t
    · linear_combination v 3 * Real.cos_sq_add_sin_sq t
    · linear_combination v 5 * Real.cos_sq_add_sin_sq t
    · linear_combination v 6 * Real.cos_sq_add_sin_sq t
  right_inv v := by
    funext i
    fin_cases i <;> simp
    · linear_combination v 0 * Real.cos_sq_add_sin_sq t
    · linear_combination v 3 * Real.cos_sq_add_sin_sq t
    · linear_combination v 5 * Real.cos_sq_add_sin_sq t
    · linear_combination v 6 * Real.cos_sq_add_sin_sq t
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' a v := by funext i; fin_cases i <;> simp <;> ring

/-- The path acts trivially on the real unit coordinate. -/
-- Review role: SUPPORT | OctonionicInverterPath.transport
def transport (t : ℝ) : Horizontal ≃ₗ[ℝ] Horizontal :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (vertical t)

/-- The calculated rotations preserve the SAME Euclidean vertical pairing.
This is not an assertion about the default Pi sup norm on coordinates. -/
-- Review role: MAIN | OctonionicInverterPath.vertical_gram
theorem vertical_gram (t : ℝ) (u v : Vertical) :
    gram (vertical t u) (vertical t v) = gram u v := by
  simp [gram, vertical, Fin.sum_univ_succ]
  linear_combination (u 0 * v 0 + u 3 * v 3 + u 5 * v 5 + u 6 * v 6) *
    Real.cos_sq_add_sin_sq t

/-- Preservation of the Fano cross product is verified at every parameter. -/
-- Review role: MAIN | OctonionicInverterPath.vertical_cross
theorem vertical_cross (t : ℝ) (u v : Vertical) :
    cross (vertical t u) (vertical t v) = vertical t (cross u v) := by
  funext i
  fin_cases i <;> simp [cross, vertical]
  · ring
  · linear_combination (u 3 * v 0 - u 0 * v 3 + u 5 * v 6 - u 6 * v 5) *
      Real.cos_sq_add_sin_sq t
  · linear_combination (u 3 * v 5 - u 5 * v 3 + u 6 * v 0 - u 0 * v 6) *
      Real.cos_sq_add_sin_sq t
  · ring
  · linear_combination (u 6 * v 3 - u 3 * v 6 + u 5 * v 0 - u 0 * v 5) *
      Real.cos_sq_add_sin_sq t
  · ring
  · ring

/-- The entire real metric, including the unit coordinate, is preserved. -/
-- Review role: BRIDGE | OctonionicInverterPath.transport_metric
theorem transport_metric (t : ℝ) (x y : Horizontal) :
    (transport t x).1 * (transport t y).1 + gram (transport t x).2 (transport t y).2 =
      x.1 * y.1 + gram x.2 y.2 := by
  change x.1 * y.1 + gram (vertical t x.2) (vertical t y.2) = _
  rw [vertical_gram]

/-- Every path member is an actual algebra automorphism, with no octonionic
unit multiplication treated as an associative group action. -/
-- Review role: MAIN | OctonionicInverterPath.transport_product
theorem transport_product (t : ℝ) (x y : Horizontal) :
    octMul (transport t x) (transport t y) = transport t (octMul x y) := by
  apply Prod.ext
  · exact congrArg (fun r : ℝ => x.1 * y.1 - r) (vertical_gram t x.2 y.2)
  · change x.1 • vertical t y.2 + y.1 • vertical t x.2 +
      cross (vertical t x.2) (vertical t y.2) =
      vertical t (x.1 • y.2 + y.1 • x.2 + cross x.2 y.2)
    rw [vertical_cross, map_add, map_add, map_smul, map_smul]

/-- The ordered vector-valued boundary bracket follows the SAME path. -/
-- Review role: MAIN | OctonionicInverterPath.transport_bracket
theorem transport_bracket (t : ℝ) (x y : Horizontal) :
    beta (transport t x) (transport t y) = vertical t (beta x y) := by
  have hc : octConj (transport t x) = transport t (octConj x) := by
    apply Prod.ext
    · rfl
    · exact (map_neg (vertical t) x.2).symm
  rw [beta, hc, transport_product]
  rfl

private theorem transport_apply (t : ℝ) (x : Horizontal) :
    transport t x = (x.1, vertical t x.2) := rfl

private theorem slice_apply (z : Fin 2 → ℂ) :
    slice z = ((z 0).re, ![(z 0).im, (z 1).re, 0, (z 1).im, 0, 0, 0]) := rfl

private theorem vertical_apply (t : ℝ) (v : Vertical) :
    vertical t v = ![Real.cos t * v 0 + Real.sin t * v 3, v 1, v 2,
      Real.cos t * v 3 - Real.sin t * v 0, v 4,
      Real.cos t * v 5 + Real.sin t * v 6,
      Real.cos t * v 6 - Real.sin t * v 5] := rfl

/-- The reference real slice is preserved throughout. Its two imaginary
coordinates rotate while both real coordinates stay fixed, so the action
need not be complex-linear or conjugate-linear at intermediate parameters. -/
-- Review role: MAIN | OctonionicInverterPath.transport_slice
theorem transport_slice (t : ℝ) (z : Fin 2 → ℂ) :
    transport t (slice z) = slice
      ![(⟨(z 0).re, Real.cos t * (z 0).im + Real.sin t * (z 1).im⟩ : ℂ),
        (⟨(z 1).re, Real.cos t * (z 1).im - Real.sin t * (z 0).im⟩ : ℂ)] := by
  rw [transport_apply, slice_apply, slice_apply, vertical_apply]
  simp

/-- Joint continuity is calculated in the existing real coordinate topology. -/
-- Review role: MAIN | OctonionicInverterPath.transport_continuous
theorem transport_continuous :
    Continuous (fun p : ℝ × Horizontal => transport p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × Horizontal => Real.cos p.1) :=
    Real.continuous_cos.comp continuous_fst
  have hs : Continuous (fun p : ℝ × Horizontal => Real.sin p.1) :=
    Real.continuous_sin.comp continuous_fst
  have hv (i : Fin 7) : Continuous (fun p : ℝ × Horizontal => p.2.2 i) :=
    (continuous_apply i).comp continuous_snd.snd
  change Continuous (fun p : ℝ × Horizontal =>
    (p.2.1, ![Real.cos p.1 * p.2.2 0 + Real.sin p.1 * p.2.2 3,
      p.2.2 1, p.2.2 2,
      Real.cos p.1 * p.2.2 3 - Real.sin p.1 * p.2.2 0, p.2.2 4,
      Real.cos p.1 * p.2.2 5 + Real.sin p.1 * p.2.2 6,
      Real.cos p.1 * p.2.2 6 - Real.sin p.1 * p.2.2 5]))
  apply Continuous.prodMk
  · exact continuous_snd.fst
  · apply continuous_pi
    intro i
    fin_cases i
    · exact (hc.mul (hv 0)).add (hs.mul (hv 3))
    · exact hv 1
    · exact hv 2
    · exact (hc.mul (hv 3)).sub (hs.mul (hv 0))
    · exact hv 4
    · exact (hc.mul (hv 5)).add (hs.mul (hv 6))
    · exact (hc.mul (hv 6)).sub (hs.mul (hv 5))

/-- The initial transport is exactly the identity on all octonion coordinates. -/
-- Review role: BRIDGE | OctonionicInverterPath.transport_zero
theorem transport_zero (x : Horizontal) : transport 0 x = x := by
  rw [transport_apply, vertical_apply]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp

private theorem inverter_apply (x : Horizontal) :
    inverter x = (x.1, ![-x.2 0, x.2 1, x.2 2, -x.2 3, x.2 4, -x.2 5, -x.2 6]) := rfl

/-- The final member is the SAME inverter used by the compact kernel probe. -/
-- Review role: MAIN | OctonionicInverterPath.transport_pi
theorem transport_pi (x : Horizontal) : transport Real.pi x = inverter x := by
  rw [transport_apply, vertical_apply, inverter_apply]
  simp

end Drk.FPL.OctonionicInverterPath
