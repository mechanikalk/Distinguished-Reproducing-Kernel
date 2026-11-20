import Drk.Papers.NoFreeParameters.RealSliceResponseAudit

/-!
Differentiate the actual enriched produced marker along the real rotating
input, keeping the spatial evaluation point fixed. Both signed kernels have
the nonzero response 3/4 at the half-coordinate probe. This is an ordinary
label-motion response, distinct from the native primitive response: its
velocity is killed by the spatial marker jet and has squared norm one.
Thus it fails the metric-normal test defining the primitive carrier.
All sections below are the restricted actual content from the same enriched
history; no new proposal or real-family exclusion is asserted.

Moving the probe by the same real rotation preserves its evaluation exactly.
The two separate partial derivatives are 3/4 and -3/4, despite the zero native
primitive carrier. Thus a nonzero canceled contribution is not, by cancellation
alone, identified with a primitive phase contribution.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Drk.FPL.RealProducedMarkerResponse

open Matrix RealSliceResponseAudit
open scoped InnerProductSpace

private theorem marker_pairing (x : RealVec) (t : ℝ) :
    inner ℝ x ((1 / 2 : ℝ) • realAnchor t) =
      (x 0 * Real.sin t - x 1 * Real.cos t) / 2 := by
  simp [realAnchor, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  ring

/-- The varying section is literal produced content of the enriched successor. -/
-- Review role: BRIDGE | RealProducedMarkerResponse.actual_marker_formula
theorem actual_marker_formula (compact : Bool) (x : RealVec) (t : ℝ) :
    restrictedMarker compact t x =
      if compact then (1 + (x 0 * Real.sin t - x 1 * Real.cos t) / 2) ^ 3
      else ((1 - (x 0 * Real.sin t - x 1 * Real.cos t) / 2) ^ 3)⁻¹ := by
  rw [actual_marker_restricts]
  simp only [RealMarkerJet.kernel, marker_pairing]

private theorem pairing_hasDerivAt (x : RealVec) :
    HasDerivAt (fun t : ℝ => (x 0 * Real.sin t - x 1 * Real.cos t) / 2)
      (x 0 / 2) 0 := by
  simpa using (((Real.hasDerivAt_sin 0).const_mul (x 0)).sub
    ((Real.hasDerivAt_cos 0).const_mul (x 1))).div_const 2

/-- Exact compact response at any fixed real spatial evaluation point. -/
-- Review role: MAIN | RealProducedMarkerResponse.compact_marker_derivative
theorem compact_marker_derivative (x : RealVec) :
    HasDerivAt (fun t : ℝ => restrictedMarker true t x)
      ((3 / 2 : ℝ) * x 0 * (1 - x 1 / 2) ^ 2) 0 := by
  have hd := ((pairing_hasDerivAt x).const_add 1).fun_pow 3
  simp only [actual_marker_formula, ↓reduceIte]
  convert hd using 1
  simp
  ring

/-- Exact noncompact response away from its original scalar denominator. -/
-- Review role: MAIN | RealProducedMarkerResponse.noncompact_marker_derivative
theorem noncompact_marker_derivative (x : RealVec) (hx : 1 + x 1 / 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => restrictedMarker false t x)
      (((3 / 2 : ℝ) * x 0) / (1 + x 1 / 2) ^ 4) 0 := by
  have hbase : 1 - (x 0 * Real.sin 0 - x 1 * Real.cos 0) / 2 ≠ 0 := by
    simpa only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub,
      neg_div, sub_neg_eq_add] using hx
  have hd := (((pairing_hasDerivAt x).const_sub 1).fun_pow 3).fun_inv
    (pow_ne_zero 3 hbase)
  simp only [actual_marker_formula, Bool.false_eq_true, ↓reduceIte]
  convert hd using 1
  simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub,
    neg_div, sub_neg_eq_add]
  have hratio (a b : ℝ) (hb : b ≠ 0) :
      ((3 / 2 : ℝ) * a) / b ^ 4 = -(3 * b ^ (3 - 1) * -(a / 2)) / (b ^ 3) ^ 2 := by
    field_simp
  simpa only [neg_div, Nat.cast_ofNat] using hratio (x 0) (1 + x 1 / 2) hx

/-- The interior spatial probe e0/2. -/
-- Review role: SUPPORT | RealProducedMarkerResponse.halfProbe
def halfProbe : RealVec := WithLp.toLp 2 ![1 / 2, 0]

/-- Both actual signed constructions visibly respond at the same fixed probe. -/
-- Review role: MAIN | RealProducedMarkerResponse.actual_marker_response
theorem actual_marker_response (compact : Bool) :
    HasDerivAt (fun t : ℝ => restrictedMarker compact t halfProbe) (3 / 4) 0 := by
  cases compact
  · convert noncompact_marker_derivative halfProbe (by norm_num [halfProbe]) using 1
    norm_num [halfProbe]
  · convert compact_marker_derivative halfProbe using 1
    norm_num [halfProbe]

-- Review role: BRIDGE | RealProducedMarkerResponse.actual_marker_response_nonzero
theorem actual_marker_response_nonzero (compact : Bool) :
    deriv (fun t : ℝ => restrictedMarker compact t halfProbe) 0 ≠ 0 := by
  rw [(actual_marker_response compact).deriv]
  norm_num

/-- Move the original half-coordinate probe by the same real rotation as the
literal produced marker. This does not change the successor construction. -/
-- Review role: SUPPORT | RealProducedMarkerResponse.movingProbe
def movingProbe (t : ℝ) : RealVec :=
  WithLp.toLp 2 ![Real.cos t / 2, Real.sin t / 2]

/-- Simultaneous movement of the actual output marker and probe preserves
their initially orthogonal kernel evaluation on either signed branch. -/
-- Review role: MAIN | RealProducedMarkerResponse.simultaneous_marker_value
theorem simultaneous_marker_value (compact : Bool) (t : ℝ) :
    restrictedMarker compact t (movingProbe t) = 1 := by
  rw [actual_marker_formula]
  have hp : (movingProbe t 0 * Real.sin t - movingProbe t 1 * Real.cos t) / 2 = 0 := by
    change (Real.cos t / 2 * Real.sin t - Real.sin t / 2 * Real.cos t) / 2 = 0
    ring
  rw [hp]
  cases compact <;> norm_num

/-- The compensating derivative comes from moving the spatial probe against
the same frozen output marker; no vertical response is used or inferred. -/
-- Review role: MAIN | RealProducedMarkerResponse.frozen_marker_response
theorem frozen_marker_response (compact : Bool) :
    HasDerivAt (fun t : ℝ => restrictedMarker compact 0 (movingProbe t)) (-3 / 4) 0 := by
  have hid (t : ℝ) :
      restrictedMarker compact 0 (movingProbe t) =
        restrictedMarker compact (-t) halfProbe := by
    simp [actual_marker_formula, movingProbe, halfProbe]
    ring
  have h0 : HasDerivAt (fun t : ℝ => restrictedMarker compact t halfProbe)
      (3 / 4) (-(0 : ℝ)) := by simpa only [neg_zero] using actual_marker_response compact
  have hd := h0.comp 0 (hasDerivAt_neg (0 : ℝ))
  simpa only [neg_zero, Function.comp_def, mul_neg_one, neg_div] using hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall hid)

/-- Nonzero horizontal partials cancel for this same actual section pair.
This is a joint evaluation balance, without a primitive identification. -/
-- Review role: MAIN | RealProducedMarkerResponse.actual_two_partial_balance
theorem actual_two_partial_balance (compact : Bool) :
    deriv (fun t : ℝ => restrictedMarker compact t halfProbe) 0 = 3 / 4 ∧
    deriv (fun t : ℝ => restrictedMarker compact 0 (movingProbe t)) 0 = -3 / 4 ∧
    deriv (fun t : ℝ => restrictedMarker compact t halfProbe) 0 +
      deriv (fun t : ℝ => restrictedMarker compact 0 (movingProbe t)) 0 = 0 := by
  rw [(actual_marker_response compact).deriv, (frozen_marker_response compact).deriv]
  norm_num

/-- The ordinary actual output velocity, in the real spatial carrier. -/
-- Review role: SUPPORT | RealProducedMarkerResponse.ordinaryVelocity
def ordinaryVelocity : RealVec := WithLp.toLp 2 ![1, 0]

/-- The same velocity is tangent and jet-null, but its self-pairing is one. -/
-- Review role: DIAGNOSTIC | RealProducedMarkerResponse.ordinary_velocity_jet_and_metric
theorem ordinary_velocity_jet_and_metric (compact : Bool) :
    inner ℝ ordinaryVelocity (realAnchor 0) = 0 ∧
    RealBoundaryResponse.sectionJet (restrictedMarker compact 0) (realAnchor 0)
      ordinaryVelocity = 0 ∧
    inner ℝ ordinaryVelocity ordinaryVelocity = 1 := by
  have htangent : inner ℝ ordinaryVelocity (realAnchor 0) = 0 := by
    norm_num [ordinaryVelocity, realAnchor, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply]
  refine ⟨htangent, ?_, ?_⟩
  · rw [actual_marker_restricts]
    change deriv (RealMarkerJet.markerCurve compact (realAnchor 0) ordinaryVelocity) 0 = 0
    rw [RealMarkerJet.deriv_markerCurve compact (realAnchor_norm 0),
      RealMarkerJet.markerJet_zero_iff]
    simpa only [real_inner_comm] using htangent
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    norm_num [ordinaryVelocity]

/-- Ordinary actual motion explicitly fails annihilation of the marker-jet
nullspace. Nonzero evaluation response does not supply this missing property. -/
-- Review role: DIAGNOSTIC | RealProducedMarkerResponse.ordinary_velocity_not_jet_normal
theorem ordinary_velocity_not_jet_normal (compact : Bool) :
    ¬ ∀ w : RealVec,
      RealBoundaryResponse.sectionJet (restrictedMarker compact 0) (realAnchor 0) w = 0 →
        inner ℝ ordinaryVelocity w = 0 := by
  intro h
  have hdata := ordinary_velocity_jet_and_metric compact
  have hz := h ordinaryVelocity hdata.2.1
  rw [hdata.2.2] at hz
  norm_num at hz

end Drk.FPL.RealProducedMarkerResponse
