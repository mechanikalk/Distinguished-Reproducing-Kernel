import Drk.Papers.NoFreeParameters.SpecifiedPrimitiveResponse
import Drk.Papers.NoFreeParameters.RealBoundaryResponse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
An audit on a literal real slice of the implemented compact/noncompact
successor. Its enriched produced marker restricts to the native real cubic
marker. The native primitive carrier is zero even though the same actual
curve has nonzero ordinary output velocity and exact recursive return.
The nonzero primitive phase velocity of the complex construction leaves
this real slice. Thus it cannot be reused as a nonzero vector in its real
primitive carrier. No separate real ClosureProposal or acceptance of the
full datum over the reals is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Drk.FPL.RealSliceResponseAudit

open Matrix GlobalReturnSuccessor KernelJetCarrier IntrinsicPhaseSuccessor
open ProducedBoundaryResponse ActualPhaseResponseLine SpecifiedPrimitiveResponse
open scoped InnerProductSpace

/-- The real spatial slice, with its actual Euclidean metric. -/
-- Review role: SUPPORT | RealSliceResponseAudit.RealVec
abbrev RealVec := EuclideanSpace ℝ (Fin 2)

/-- Coordinate inclusion into the implemented complex chart. -/
-- Review role: SUPPORT | RealSliceResponseAudit.complexLabel
def complexLabel (x : RealVec) : Vec := fun j => (x j : ℂ)

/-- The real produced anchor along the already implemented rotating input. -/
-- Review role: SUPPORT | RealSliceResponseAudit.realAnchor
def realAnchor (t : ℝ) : RealVec := WithLp.toLp 2 ![Real.sin t, -Real.cos t]

-- Review role: BRIDGE | RealSliceResponseAudit.complexLabel_smul
theorem complexLabel_smul (r : ℝ) (x : RealVec) :
    complexLabel (r • x) = (r : ℂ) • complexLabel x := by
  ext j
  simp [complexLabel]

-- Review role: BRIDGE | RealSliceResponseAudit.overlap_real_labels
theorem overlap_real_labels (x y : RealVec) :
    overlap (complexLabel x) (complexLabel y) = (inner ℝ x y : ℂ) := by
  simp [overlap, complexLabel, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, mul_comm]

/-- Literal equality of both chart kernels on real labels. -/
-- Review role: MAIN | RealSliceResponseAudit.kernel_real_labels
theorem kernel_real_labels (compact : Bool) (x y : RealVec) :
    kernel compact 3 (complexLabel x) (complexLabel y) =
      (RealMarkerJet.kernel compact x y : ℂ) := by
  rw [kernel, overlap_real_labels]
  cases compact <;> simp [RealMarkerJet.kernel]

-- Review role: BRIDGE | RealSliceResponseAudit.realAnchor_norm
theorem realAnchor_norm (t : ℝ) : ‖realAnchor t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← real_inner_self_eq_norm_sq]
  simp only [realAnchor, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  nlinarith [Real.sin_sq_add_cos_sq t]

-- Review role: BRIDGE | RealSliceResponseAudit.actual_anchor_real
theorem actual_anchor_real (compact : Bool) (t : ℝ) :
    producedAnchor (rotatingState compact t) = complexLabel (realAnchor t) := by
  rw [rotatingState_output]
  ext j
  fin_cases j <;> simp [complexLabel, realAnchor]

/-- Restrict the literal indexed output marker, not a chosen comparison function. -/
-- Review role: SUPPORT | RealSliceResponseAudit.restrictedMarker
def restrictedMarker (compact : Bool) (t : ℝ) (x : RealVec) : ℝ :=
  ((((gluedProposal compact (Option Unit)).successor
      (ActualBoundaryMarker.enrich (rotatingState compact t))).content none : Section)
        (complexLabel x)).re

-- Review role: MAIN | RealSliceResponseAudit.actual_marker_restricts
theorem actual_marker_restricts (compact : Bool) (t : ℝ) :
    restrictedMarker compact t = fun x =>
      RealMarkerJet.kernel compact x ((1 / 2 : ℝ) • realAnchor t) := by
  funext x
  unfold restrictedMarker
  rw [ActualBoundaryMarker.produced_content, actual_anchor_real]
  change (kernel compact 3 (complexLabel x)
    ((1 / 2 : ℂ) • complexLabel (realAnchor t))).re = _
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [← hhalf, ← complexLabel_smul, kernel_real_labels]
  rfl

/-- The native real primitive carrier of that exact produced section is zero. -/
-- Review role: MAIN | RealSliceResponseAudit.actual_real_carrier_zero
theorem actual_real_carrier_zero (compact : Bool) (t : ℝ) :
    RealBoundaryResponse.carrier (restrictedMarker compact t) (realAnchor t) = ⊥ := by
  rw [actual_marker_restricts]
  exact RealBoundaryResponse.evaluated_carrier_eq_bot compact (realAnchor_norm t)

/-- Its maintained scalar kernel has not vanished. -/
-- Review role: BRIDGE | RealSliceResponseAudit.real_kernel_nonzero
theorem real_kernel_nonzero (compact : Bool) :
    RealMarkerJet.kernel compact (0 : RealVec) 0 = 1 := by
  cases compact <;> simp [RealMarkerJet.kernel]

/-- This actual family still has ordinary nonzero output motion. -/
-- Review role: DIAGNOSTIC | RealSliceResponseAudit.ordinary_velocity_nonzero
theorem ordinary_velocity_nonzero (compact : Bool) :
    HasDerivAt (fun t : ℝ => producedAnchor (rotatingState compact t))
      (![1, 0] : Vec) 0 ∧ (![1, 0] : Vec) ≠ 0 ∧
      (![1, 0] : Vec) ∉ ActualBoundaryPhasePlane.actualPlane (rotatingState compact 0) := by
  refine ⟨rotatingState_derivative compact, ?_, rotatingState_velocity_outside_plane compact⟩
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- The already calculated primitive velocity points out of the real slice. -/
-- Review role: DIAGNOSTIC | RealSliceResponseAudit.phase_velocity_formula
theorem phase_velocity_formula (compact : Bool) :
    responseVector (rotatingState compact 0) = (![0, -Complex.I] : Vec) := by
  ext j
  fin_cases j <;> simp [responseVector, rotatingState, CarriedAnchorFrame.companion]

-- Review role: DIAGNOSTIC | RealSliceResponseAudit.phase_velocity_not_real
theorem phase_velocity_not_real (compact : Bool) :
    responseVector (rotatingState compact 0) ∉ Set.range complexLabel := by
  rintro ⟨x, hx⟩
  rw [phase_velocity_formula] at hx
  have h1 := congrArg (fun v : Vec => (v 1).im) hx
  norm_num [complexLabel] at h1

/-- Joint certificate on the same implemented input curve. Exact recursive
return and nonzero ordinary motion do not identify a primitive real response. -/
-- Review role: MAIN | RealSliceResponseAudit.same_construction_certificate
theorem same_construction_certificate (compact : Bool) :
    RealMarkerJet.kernel compact (0 : RealVec) 0 = 1 ∧
    RealBoundaryResponse.carrier (restrictedMarker compact 0) (realAnchor 0) = ⊥ ∧
    (HasDerivAt (fun t : ℝ => producedAnchor (rotatingState compact t))
      (![1, 0] : Vec) 0 ∧ (![1, 0] : Vec) ≠ 0) ∧
    responseVector (rotatingState compact 0) ∉ Set.range complexLabel ∧
    (∀ t n, (gluedProposal compact (Option Unit)).action
      (((gluedProposal compact (Option Unit)).successor^[n])
        (ActualBoundaryMarker.enrich (rotatingState compact t))) =
        some (kernel compact 3,
          ((gluedProposal compact (Option Unit)).successor^[n + 1])
            (ActualBoundaryMarker.enrich (rotatingState compact t)))) := by
  refine ⟨real_kernel_nonzero compact, actual_real_carrier_zero compact 0,
    ⟨(ordinary_velocity_nonzero compact).1, (ordinary_velocity_nonzero compact).2.1⟩,
    phase_velocity_not_real compact, ?_⟩
  intro t n
  exact DRK.RecursiveResponse.orbit_output (gluedProposal compact (Option Unit))
    (gluedDomain compact (Option Unit)) (glued_branch compact (Option Unit))
    (ActualBoundaryMarker.admitted (rotatingState_admitted compact t)) n

end Drk.FPL.RealSliceResponseAudit
