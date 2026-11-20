import Drk.Papers.NoFreeParameters.MetricReturn
import Drk.Papers.NoFreeParameters.ScalarResponse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Real scalar readouts supplied by the maintained metric and an actual response.

For an actual curve derivative v, the continuous real functional <v, ->
detects that same derivative with value ||v||^2. No complex scalar action,
quadratic identity, rank assumption, or separately chosen covector is required
for this construction. Its transport law moves the response and test vector
together. Invariance of a FIXED readout is proved equivalent to fixing v;
covariance between different inputs is not silently promoted to invariance.

The generator specialization uses v = Q u for a real continuous linear Q.
The explicit relation Q^2 = kappa I, with nonzero kappa and anchor, supplies
nonvanishing rather than assuming Q u is nonzero. The real exponential orbit
also supplies a curve with that derivative. These results do not assert that
the full recursive datum has supplied this quadratic, this generator/flow
identification, or descent of this functional to the primitive boundary layer.
The arbitrary-response statements apply before any such identifications.
-/

noncomputable section
namespace Drk.FPL.RealGeneratedScalarReadout

open Filter Topology
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The maintained real metric supplies the functional from the same response. -/
-- Review role: SUPPORT | RealGeneratedScalarReadout.responseReadout
def responseReadout (v : E) : E →L[ℝ] ℝ := innerSL ℝ v

-- Review role: SUPPORT | RealGeneratedScalarReadout.response_readout_apply
theorem response_readout_apply (v w : E) : responseReadout v w = ⟪v, w⟫_ℝ := rfl

-- Review role: BRIDGE | RealGeneratedScalarReadout.response_readout_self
theorem response_readout_self (v : E) : responseReadout v v = ‖v‖ ^ 2 :=
  real_inner_self_eq_norm_sq v

/-- Nonzero actual response supplies a nonzero scalar functional. -/
-- Review role: MAIN | RealGeneratedScalarReadout.response_readout_nonzero
theorem response_readout_nonzero {v : E} (hv : v ≠ 0) : responseReadout v ≠ 0 := by
  intro hzero
  have hpos : 0 < responseReadout v v := by
    rw [response_readout_self]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact (ne_of_gt hpos) (by rw [hzero]; rfl)

/-- The scalar derivative is computed from the same actual curve derivative. -/
-- Review role: MAIN | RealGeneratedScalarReadout.response_curve_derivative
theorem response_curve_derivative {curve : ℝ → E} {v : E}
    (hcurve : HasDerivAt curve v 0) :
    HasDerivAt (fun t => responseReadout v (curve t - curve 0)) (‖v‖ ^ 2) 0 := by
  have h := (responseReadout v).hasFDerivAt.comp_hasDerivAt 0
    (hcurve.sub_const (curve 0))
  simpa only [response_readout_self] using h

-- Review role: MAIN | RealGeneratedScalarReadout.response_curve_witness
theorem response_curve_witness {curve : ℝ → E} {v : E}
    (hcurve : HasDerivAt curve v 0) (hv : v ≠ 0) :
    responseReadout v ≠ 0 ∧
    HasDerivAt (fun t => responseReadout v (curve t - curve 0)) (‖v‖ ^ 2) 0 ∧
      0 < ‖v‖ ^ 2 :=
  ⟨response_readout_nonzero hv, response_curve_derivative hcurve,
    sq_pos_of_pos (norm_pos_iff.mpr hv)⟩

/-- A norm-preserving actual curve has zero base readout; its nonzero tangent
readout is a different quantity from a changing norm or returned kernel. -/
-- Review role: BRIDGE | RealGeneratedScalarReadout.response_readout_at_anchor_zero
theorem response_readout_at_anchor_zero {curve : ℝ → E} {v : E}
    (hcurve : HasDerivAt curve v 0)
    (hmetric : ∀ᶠ t in 𝓝 (0 : ℝ), ‖curve t‖ = ‖curve 0‖) :
    responseReadout v (curve 0) = 0 := by
  have h := MetricReturn.inner_zero_of_preserved_norm rfl hcurve hmetric
  simpa only [response_readout_apply, real_inner_comm] using h

/-- Exact covariance between the readouts generated at transported inputs. -/
-- Review role: MAIN | RealGeneratedScalarReadout.response_readout_transport
theorem response_readout_transport (U : E ≃ₗᵢ[ℝ] F) (v w : E) :
    responseReadout (U v) (U w) = responseReadout v w :=
  U.inner_map_map v w

/-- Fixed-readout invariance is exactly the fixed-response obligation. -/
-- Review role: MAIN | RealGeneratedScalarReadout.response_readout_invariant_iff
theorem response_readout_invariant_iff (U : E ≃ₗᵢ[ℝ] E) (v : E) :
    (∀ w, responseReadout v (U w) = responseReadout v w) ↔ U v = v := by
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro w
    obtain ⟨z, rfl⟩ := U.surjective w
    rw [U.inner_map_map]
    exact (h z).symm
  · intro h w
    simpa only [h] using response_readout_transport U v w

/-- In a Hilbert space the scalar's Riesz normal is the original response. -/
-- Review role: BRIDGE | RealGeneratedScalarReadout.response_normal
theorem response_normal [CompleteSpace E] (v : E) :
    ScalarResponse.normal (responseReadout v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [ScalarResponse.normal_represents]
  rfl

-- Review role: BRIDGE | RealGeneratedScalarReadout.response_absorber
theorem response_absorber [CompleteSpace E] (v : E) :
    ScalarResponse.absorber (responseReadout v) = Submodule.span ℝ {v} := by
  rw [ScalarResponse.absorber, response_normal]

/-- The scalar generated jointly by the real operator and carried anchor. -/
-- Review role: SUPPORT | RealGeneratedScalarReadout.readout
def readout (Q : E →L[ℝ] E) (u : E) : E →L[ℝ] ℝ := responseReadout (Q u)

/-- The nonzero quadratic prevents a nonzero anchor from having zero response. -/
-- Review role: MAIN | RealGeneratedScalarReadout.generator_response_nonzero
theorem generator_response_nonzero (Q : E →L[ℝ] E) {κ : ℝ}
    (hquad : Q * Q = κ • 1) (hκ : κ ≠ 0) {u : E} (hu : u ≠ 0) : Q u ≠ 0 := by
  intro hzero
  have h := congrArg (fun T : E →L[ℝ] E => T u) hquad
  change Q (Q u) = κ • u at h
  rw [hzero, map_zero] at h
  exact (smul_ne_zero hκ hu) h.symm

-- Review role: MAIN | RealGeneratedScalarReadout.readout_nonzero
theorem readout_nonzero (Q : E →L[ℝ] E) {κ : ℝ}
    (hquad : Q * Q = κ • 1) (hκ : κ ≠ 0) {u : E} (hu : u ≠ 0) :
    readout Q u ≠ 0 :=
  response_readout_nonzero (generator_response_nonzero Q hquad hκ hu)

/-- The affine tangent probe differentiates to the squared norm of Q u. -/
-- Review role: BRIDGE | RealGeneratedScalarReadout.readout_affine_derivative
theorem readout_affine_derivative (Q : E →L[ℝ] E) (u : E) :
    HasDerivAt (fun t : ℝ => readout Q u (u + t • Q u)) (‖Q u‖ ^ 2) 0 := by
  have hc : HasDerivAt (fun t : ℝ => u + t • Q u) (Q u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q u)).const_add u
  have h := (readout Q u).hasFDerivAt.comp_hasDerivAt 0 hc
  simpa only [readout, response_readout_self] using h

-- Review role: MAIN | RealGeneratedScalarReadout.readout_affine_witness
theorem readout_affine_witness (Q : E →L[ℝ] E) {κ : ℝ}
    (hquad : Q * Q = κ • 1) (hκ : κ ≠ 0) {u : E} (hu : u ≠ 0) :
    readout Q u ≠ 0 ∧
    HasDerivAt (fun t : ℝ => readout Q u (u + t • Q u)) (‖Q u‖ ^ 2) 0 ∧
      0 < ‖Q u‖ ^ 2 := by
  have hv := generator_response_nonzero Q hquad hκ hu
  exact ⟨readout_nonzero Q hquad hκ hu, readout_affine_derivative Q u,
    sq_pos_of_pos (norm_pos_iff.mpr hv)⟩

/-- Transport of the same operator and anchor supplies readout covariance. -/
-- Review role: MAIN | RealGeneratedScalarReadout.readout_transport
theorem readout_transport (U : E ≃ₗᵢ[ℝ] F) (Q : E →L[ℝ] E) (Q' : F →L[ℝ] F)
    (hintertwine : ∀ w, Q' (U w) = U (Q w)) (u w : E) :
    readout Q' (U u) (U w) = readout Q u w := by
  rw [readout, hintertwine]
  exact response_readout_transport U (Q u) w

/-- Stabilizing the full generated operator AND anchor fixes the readout. -/
-- Review role: MAIN | RealGeneratedScalarReadout.readout_invariant_of_fixed_generated_input
theorem readout_invariant_of_fixed_generated_input (U : E ≃ₗᵢ[ℝ] E)
    (Q : E →L[ℝ] E) (u : E) (hQ : ∀ w, Q (U w) = U (Q w)) (hu : U u = u) :
    ∀ w, readout Q u (U w) = readout Q u w := by
  intro w
  simpa only [hu] using readout_transport U Q Q hQ u w

/-- This exact equivalence also records when a fixed generated scalar fails
to be invariant; preservation of an unrelated kernel is not substituted. -/
-- Review role: BRIDGE | RealGeneratedScalarReadout.readout_invariant_iff
theorem readout_invariant_iff (U : E ≃ₗᵢ[ℝ] E) (Q : E →L[ℝ] E) (u : E) :
    (∀ w, readout Q u (U w) = readout Q u w) ↔ U (Q u) = Q u :=
  response_readout_invariant_iff U (Q u)

section Exponential

variable [CompleteSpace E]

/-- The real operator exponential supplies its own response curve. Identifying
this orbit with the construction's actual flow remains a realization fact. -/
-- Review role: BRIDGE | RealGeneratedScalarReadout.generator_flow_derivative
theorem generator_flow_derivative (Q : E →L[ℝ] E) (u : E) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • Q)) u) (Q u) 0 := by
  have h := (hasDerivAt_exp_smul_const Q (0 : ℝ)).clm_apply
    (hasDerivAt_const (0 : ℝ) u)
  simpa using h

/-- The generated real scalar detects the derivative of this same real flow. -/
-- Review role: MAIN | RealGeneratedScalarReadout.readout_flow_witness
theorem readout_flow_witness (Q : E →L[ℝ] E) {κ : ℝ}
    (hquad : Q * Q = κ • 1) (hκ : κ ≠ 0) {u : E} (hu : u ≠ 0) :
    readout Q u ≠ 0 ∧
    HasDerivAt (fun t : ℝ => readout Q u ((NormedSpace.exp (t • Q)) u - u))
      (‖Q u‖ ^ 2) 0 ∧ 0 < ‖Q u‖ ^ 2 := by
  simpa only [readout, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply] using
    response_curve_witness (generator_flow_derivative Q u)
      (generator_response_nonzero Q hquad hκ hu)

end Exponential
end Drk.FPL.RealGeneratedScalarReadout
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
