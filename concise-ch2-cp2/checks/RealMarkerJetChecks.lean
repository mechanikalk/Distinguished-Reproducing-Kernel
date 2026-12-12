import Drk.Papers.NoFreeParameters.RealMarkerJet

noncomputable section
open Drk.FPL RealMarkerJet

-- The original half-marker values are retained, and differ between the two
-- signs before differentiation.
example : markerCurve true (1 : ℝ) 2 0 = 125 / 64 ∧
    markerCurve false (1 : ℝ) 2 0 = 64 / 27 := by
  constructor <;> norm_num [markerCurve, kernel, RCLike.inner_apply]

-- Real one-dimensional probes verify both unrescaled derivative constants.
private theorem probe_inner : inner ℝ (1 : ℝ) 2 = 2 := by
  have he : (2 : ℝ) = (2 : ℝ) • (1 : ℝ) := by norm_num
  calc
    inner ℝ (1 : ℝ) 2 = inner ℝ (1 : ℝ) ((2 : ℝ) • (1 : ℝ)) := congrArg _ he
    _ = 2 := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; norm_num

example : HasDerivAt (markerCurve true (1 : ℝ) 2) (75 / 32) 0 := by
  have h := compact_marker_hasDerivAt (q := (1 : ℝ)) (by norm_num) (2 : ℝ)
  norm_num [probe_inner] at h
  exact h

example : HasDerivAt (markerCurve false (1 : ℝ) 2) (128 / 27) 0 := by
  have h := noncompact_marker_hasDerivAt (q := (1 : ℝ)) (by norm_num) (2 : ℝ)
  norm_num [probe_inner] at h
  exact h

-- The real jet vanishes on tangent directions; this is not a constructed
-- complex phase detector or a nonzero primitive response claim.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (compact : Bool) {q v : E} (hq : ‖q‖ = 1) (hv : inner ℝ q v = 0) :
    deriv (markerCurve compact q v) 0 = 0 := by
  rw [deriv_markerCurve compact hq]
  exact (markerJet_zero_iff compact q v).mpr hv

#print axioms coefficient_pos
#print axioms coefficient_ne_zero
#print axioms marker_pairing
#print axioms compact_marker_hasDerivAt
#print axioms noncompact_marker_hasDerivAt
#print axioms markerJet_apply
#print axioms markerCurve_hasDerivAt
#print axioms deriv_markerCurve
#print axioms markerJet_zero_iff
#print axioms ker_markerJet_eq_radial_orthogonal
#print axioms markerJet_radial
#print axioms kernel_transport
#print axioms markerJet_transport
