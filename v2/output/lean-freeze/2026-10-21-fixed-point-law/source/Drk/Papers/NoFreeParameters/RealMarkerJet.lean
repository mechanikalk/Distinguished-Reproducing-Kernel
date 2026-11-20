import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic

/-!
The literal half-marker calculation over a real inner-product carrier. The
compact cubic and inverse cubic use the same endpoints as the constructed
complex marker: x(t)=(q+t v)/2 and y=q/2. Their spatial first derivatives at
a unit q are respectively (75/64)<q,v> and (64/27)<q,v>.

The derived real-linear readout has exactly the radial orthogonal nullspace.
No complex structure, finite dimension, completeness, geometric boundary
identification, or scalar-family exclusion is assumed or concluded here.
-/

noncomputable section
namespace Drk.FPL.RealMarkerJet

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two literal signed real kernels, with their original cubic weight. -/
-- Review role: SUPPORT | RealMarkerJet.kernel
def kernel (compact : Bool) (x y : E) : ℝ :=
  if compact then (1 + inner ℝ x y) ^ 3 else ((1 - inner ℝ x y) ^ 3)⁻¹

/-- Vary the spatial endpoint of the retained half-marker section. -/
-- Review role: SUPPORT | RealMarkerJet.markerCurve
def markerCurve (compact : Bool) (q v : E) (t : ℝ) : ℝ :=
  kernel compact ((1 / 2 : ℝ) • (q + t • v)) ((1 / 2 : ℝ) • q)

/-- The unrescaled coefficients calculated from the two literal kernels. -/
-- Review role: SUPPORT | RealMarkerJet.coefficient
def coefficient (compact : Bool) : ℝ := if compact then 75 / 64 else 64 / 27

/-- The calculated first-jet readout as a continuous real-linear functional. -/
-- Review role: SUPPORT | RealMarkerJet.markerJet
def markerJet (compact : Bool) (q : E) : E →L[ℝ] ℝ :=
  coefficient compact • innerSL ℝ q

-- Review role: BRIDGE | RealMarkerJet.coefficient_pos
theorem coefficient_pos (compact : Bool) : 0 < coefficient compact := by
  cases compact <;> norm_num [coefficient]

-- Review role: BRIDGE | RealMarkerJet.coefficient_ne_zero
theorem coefficient_ne_zero (compact : Bool) : coefficient compact ≠ 0 :=
  ne_of_gt (coefficient_pos compact)

/-- The half-marker pairing is affine in the varied direction. -/
-- Review role: BRIDGE | RealMarkerJet.marker_pairing
theorem marker_pairing {q : E} (hq : ‖q‖ = 1) (v : E) (t : ℝ) :
    inner ℝ ((1 / 2 : ℝ) • (q + t • v)) ((1 / 2 : ℝ) • q) =
      1 / 4 + t * (inner ℝ q v / 4) := by
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hq, real_inner_comm v q]
  ring

/-- Direct derivative of the compact cubic marker, without rescaling its
kernel or identifying a complex phase direction. -/
-- Review role: MAIN | RealMarkerJet.compact_marker_hasDerivAt
theorem compact_marker_hasDerivAt {q : E} (hq : ‖q‖ = 1) (v : E) :
    HasDerivAt (markerCurve true q v) ((75 / 64 : ℝ) * inner ℝ q v) 0 := by
  have hb : HasDerivAt (fun t : ℝ => 1 / 4 + t * (inner ℝ q v / 4))
      (inner ℝ q v / 4) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ q v / 4)).const_add (1 / 4)
  have hc := (hb.const_add 1).fun_pow 3
  have he : markerCurve true q v =
      (fun t : ℝ => (1 + (1 / 4 + t * (inner ℝ q v / 4))) ^ 3) := by
    funext t
    simp only [markerCurve, kernel, ↓reduceIte, marker_pairing hq]
  rw [he]
  convert hc using 1
  norm_num
  ring

/-- Direct derivative of the inverse cubic at the same half-marker. Its
denominator is 3/4 at the event, so the inverse derivative is legitimate. -/
-- Review role: MAIN | RealMarkerJet.noncompact_marker_hasDerivAt
theorem noncompact_marker_hasDerivAt {q : E} (hq : ‖q‖ = 1) (v : E) :
    HasDerivAt (markerCurve false q v) ((64 / 27 : ℝ) * inner ℝ q v) 0 := by
  have hb : HasDerivAt (fun t : ℝ => 1 / 4 + t * (inner ℝ q v / 4))
      (inner ℝ q v / 4) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ q v / 4)).const_add (1 / 4)
  have hc := ((hb.const_sub 1).fun_pow 3).fun_inv (by norm_num)
  have he : markerCurve false q v =
      (fun t : ℝ => ((1 - (1 / 4 + t * (inner ℝ q v / 4))) ^ 3)⁻¹) := by
    funext t
    simp only [markerCurve, kernel, Bool.false_eq_true, ↓reduceIte, marker_pairing hq]
  rw [he]
  convert hc using 1
  norm_num
  ring

-- Review role: BRIDGE | RealMarkerJet.markerJet_apply
theorem markerJet_apply (compact : Bool) (q v : E) :
    markerJet compact q v = coefficient compact * inner ℝ q v := rfl

/-- Both explicit calculations supply the same readout interface. -/
-- Review role: MAIN | RealMarkerJet.markerCurve_hasDerivAt
theorem markerCurve_hasDerivAt (compact : Bool) {q : E} (hq : ‖q‖ = 1) (v : E) :
    HasDerivAt (markerCurve compact q v) (markerJet compact q v) 0 := by
  cases compact
  · exact noncompact_marker_hasDerivAt hq v
  · exact compact_marker_hasDerivAt hq v

/-- The linear functional is the derivative of the literal kernel section. -/
-- Review role: MAIN | RealMarkerJet.deriv_markerCurve
theorem deriv_markerCurve (compact : Bool) {q : E} (hq : ‖q‖ = 1) (v : E) :
    deriv (markerCurve compact q v) 0 = markerJet compact q v :=
  (markerCurve_hasDerivAt compact hq v).deriv

/-- Its zero directions are exactly the real orthogonal directions. -/
-- Review role: MAIN | RealMarkerJet.markerJet_zero_iff
theorem markerJet_zero_iff (compact : Bool) (q v : E) :
    markerJet compact q v = 0 ↔ inner ℝ q v = 0 := by
  rw [markerJet_apply, mul_eq_zero]
  simp only [coefficient_ne_zero compact, false_or]

/-- The first spatial jet has radial, rather than complex-contact, nullspace. -/
-- Review role: MAIN | RealMarkerJet.ker_markerJet_eq_radial_orthogonal
theorem ker_markerJet_eq_radial_orthogonal (compact : Bool) (q : E) :
    (markerJet compact q).ker = (Submodule.span ℝ {q})ᗮ := by
  ext v
  change markerJet compact q v = 0 ↔ v ∈ (Submodule.span ℝ {q})ᗮ
  rw [markerJet_zero_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- The radial direction is detected, with the original nonzero coefficient. -/
-- Review role: MAIN | RealMarkerJet.markerJet_radial
theorem markerJet_radial (compact : Bool) {q : E} (hq : ‖q‖ = 1) :
    markerJet compact q q = coefficient compact := by
  rw [markerJet_apply, real_inner_self_eq_norm_sq, hq]
  simp

/-- Exact metric transport preserves both signed real kernels. -/
-- Review role: BRIDGE | RealMarkerJet.kernel_transport
theorem kernel_transport (compact : Bool) (U : E ≃ₗ[ℝ] E)
    (hmetric : ∀ x y, inner ℝ (U x) (U y) = inner ℝ x y) (x y : E) :
    kernel compact (U x) (U y) = kernel compact x y := by
  simp only [kernel, hmetric]

/-- The calculated jet transforms under real metric transport; no complex
transport category has been inserted into this covariance calculation. -/
-- Review role: MAIN | RealMarkerJet.markerJet_transport
theorem markerJet_transport (compact : Bool) (U : E ≃ₗ[ℝ] E)
    (hmetric : ∀ x y, inner ℝ (U x) (U y) = inner ℝ x y) (q v : E) :
    markerJet compact (U q) (U v) = markerJet compact q v := by
  simp only [markerJet_apply, hmetric]

end Drk.FPL.RealMarkerJet
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
