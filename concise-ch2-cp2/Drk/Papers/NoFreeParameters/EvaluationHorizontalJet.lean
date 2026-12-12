import Drk.Papers.NoFreeParameters.ReproductiveAdjointCovariance

/-!
The horizontal metric of a normalized real evaluation is derived from the
SAME evaluation and Hilbert adjoint. It is an operator on its entire value
space, not a selected scalar part of a kernel. For an actual differentiable
coisometry curve, its value on c is the squared first response of the
orthogonal evaluation projector applied to the inserted value E* c.

A moving orthogonal change of value frame adds a vertical term C E to the
first derivative. This term cancels from the horizontal jet; its positive
operator metric transforms by orthogonal conjugation. No complex field,
scalar Gram law, fixed fiber rank, or H/O realization is inferred.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.EvaluationHorizontalJet

open Filter Topology
open scoped RealInnerProductSpace

variable {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The actual orthogonal complement of the evaluation insertion space
when E E*=I. -/
-- Review role: SUPPORT | EvaluationHorizontalJet.complement
def complement (E : H →L[ℝ] V) : H →L[ℝ] H := 1 - E.adjoint.comp E

/-- Remove the component which only rotates the current value fiber. -/
-- Review role: SUPPORT | EvaluationHorizontalJet.horizontalJet
def horizontalJet (E J : H →L[ℝ] V) : H →L[ℝ] V := J.comp (complement E)

/-- Positive operator-valued metric on the complete evaluation value space. -/
-- Review role: SUPPORT | EvaluationHorizontalJet.metric
def metric (E J : H →L[ℝ] V) : V →L[ℝ] V :=
  (horizontalJet E J).comp (horizontalJet E J).adjoint

private theorem normalized_apply (E : H →L[ℝ] V)
    (hE : E.comp E.adjoint = 1) (c : V) : E (E.adjoint c) = c :=
  congrArg (fun T : V →L[ℝ] V => T c) hE

private theorem complement_adjoint (E : H →L[ℝ] V) :
    (complement E).adjoint = complement E := by
  simp [complement, ContinuousLinearMap.one_def]

private theorem complement_square (E : H →L[ℝ] V)
    (hE : E.comp E.adjoint = 1) : (complement E).comp (complement E) = complement E := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [complement, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, map_sub]
  rw [normalized_apply E hE]
  simp

/-- The horizontal jet is literally invisible on every inserted value. -/
-- Review role: MAIN | EvaluationHorizontalJet.horizontal_insertion_zero
theorem horizontal_insertion_zero (E J : H →L[ℝ] V)
    (hE : E.comp E.adjoint = 1) : (horizontalJet E J).comp E.adjoint = 0 := by
  apply ContinuousLinearMap.ext
  intro c
  simp [horizontalJet, complement, normalized_apply E hE]

/-- The metric is obtained by subtracting the vertical contraction from
J J*. Its formula retains the whole value-side operator. -/
-- Review role: MAIN | EvaluationHorizontalJet.metric_formula
theorem metric_formula (E J : H →L[ℝ] V) (hE : E.comp E.adjoint = 1) :
    metric E J = J.comp J.adjoint -
      (J.comp E.adjoint).comp (J.comp E.adjoint).adjoint := by
  have hc := complement_square E hE
  unfold metric horizontalJet
  rw [ContinuousLinearMap.adjoint_comp, complement_adjoint]
  calc
    (J.comp (complement E)).comp ((complement E).comp J.adjoint) =
        J.comp (((complement E).comp (complement E)).comp J.adjoint) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = J.comp ((complement E).comp J.adjoint) := by rw [hc]
    _ = _ := by simp [complement, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]

/-- Positivity comes from the actual adjoint contraction, even if the metric
operator is not a scalar multiple of the identity. -/
-- Review role: MAIN | EvaluationHorizontalJet.metric_energy
theorem metric_energy (E J : H →L[ℝ] V) (c : V) :
    inner ℝ c (metric E J c) = ‖(horizontalJet E J).adjoint c‖ ^ 2 := by
  rw [metric, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
  exact real_inner_self_eq_norm_sq _

private theorem adjoint_derivative (F : ℝ → H →L[ℝ] V) (J : H →L[ℝ] V)
    (hd : HasDerivAt F J 0) : HasDerivAt (fun t => (F t).adjoint) J.adjoint 0 :=
  (ContinuousLinearMap.adjoint : (H →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] H)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd

/-- Differentiating the SAME normalized evaluation yields the vertical
skew relation. It is not supplied as an independent generator property. -/
-- Review role: MAIN | EvaluationHorizontalJet.normalized_derivative
theorem normalized_derivative (F : ℝ → H →L[ℝ] V) (J : H →L[ℝ] V)
    (hd : HasDerivAt F J 0)
    (hnormalized : ∀ᶠ t in 𝓝 (0 : ℝ), (F t).comp (F t).adjoint = 1) :
    J.comp (F 0).adjoint + (F 0).comp J.adjoint = 0 := by
  have hp := hd.clm_comp (adjoint_derivative F J hd)
  have hc : HasDerivAt (fun t => (F t).comp (F t).adjoint) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : V →L[ℝ] V)).congr_of_eventuallyEq
      hnormalized
  exact hp.unique hc

/-- The orthogonal evaluation projector has a derivative on the full
carrier. No interchange of a spatial decoder with a presentation limit occurs. -/
-- Review role: MAIN | EvaluationHorizontalJet.projector_derivative
theorem projector_derivative (F : ℝ → H →L[ℝ] V) (J : H →L[ℝ] V)
    (hd : HasDerivAt F J 0) :
    HasDerivAt (fun t => (F t).adjoint.comp (F t))
      (J.adjoint.comp (F 0) + (F 0).adjoint.comp J) 0 :=
  (adjoint_derivative F J hd).clm_comp hd

/-- The measured first projector response of an inserted value is exactly
the horizontal metric derived from this evaluation's first jet. -/
-- Review role: MAIN | EvaluationHorizontalJet.projector_response_energy
theorem projector_response_energy (F : ℝ → H →L[ℝ] V) (J : H →L[ℝ] V)
    (hd : HasDerivAt F J 0)
    (hnormalized : ∀ᶠ t in 𝓝 (0 : ℝ), (F t).comp (F t).adjoint = 1) (c : V) :
    ‖(J.adjoint.comp (F 0) + (F 0).adjoint.comp J) ((F 0).adjoint c)‖ ^ 2 =
      inner ℝ c (metric (F 0) J c) := by
  have hzero := hnormalized.self_of_nhds
  rw [metric_energy]
  congr 1
  have ht := congrArg (fun T : V →L[ℝ] V => T c)
    (normalized_derivative F J hd hnormalized)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply] at ht
  have hv : J ((F 0).adjoint c) = -(F 0) (J.adjoint c) := eq_neg_of_add_eq_zero_left ht
  simp [horizontalJet, ContinuousLinearMap.adjoint_comp,
    complement, ContinuousLinearMap.one_def, normalized_apply _ hzero, hv, sub_eq_add_neg]

/-- A genuine orthogonal change of the value frame leaves the insertion
projector unchanged. This uses the same Hilbert metrics on both value spaces. -/
-- Review role: MAIN | EvaluationHorizontalJet.complement_value_frame
theorem complement_value_frame (E : H →L[ℝ] V) (B : V ≃ₗᵢ[ℝ] W) :
    complement ((B : V →L[ℝ] W).comp E) = complement E := by
  apply ContinuousLinearMap.ext
  intro x
  simp [complement, ContinuousLinearMap.adjoint_comp]

/-- The derivative of a moving value frame contributes C E. Normalization
annihilates this entire term, with no scalar or complex-linearity restriction. -/
-- Review role: MAIN | EvaluationHorizontalJet.horizontal_moving_frame
theorem horizontal_moving_frame (E J : H →L[ℝ] V) (hE : E.comp E.adjoint = 1)
    (B : V ≃ₗᵢ[ℝ] W) (C : V →L[ℝ] W) :
    horizontalJet ((B : V →L[ℝ] W).comp E)
      ((B : V →L[ℝ] W).comp J + C.comp E) =
      (B : V →L[ℝ] W).comp (horizontalJet E J) := by
  unfold horizontalJet
  rw [complement_value_frame]
  apply ContinuousLinearMap.ext
  intro x
  simp [complement, normalized_apply E hE]

/-- Thus changing a moving orthogonal value frame only conjugates the
operator-valued metric; it cannot alter its eigenvalues or trace. -/
-- Review role: MAIN | EvaluationHorizontalJet.metric_moving_frame
theorem metric_moving_frame (E J : H →L[ℝ] V) (hE : E.comp E.adjoint = 1)
    (B : V ≃ₗᵢ[ℝ] W) (C : V →L[ℝ] W) :
    metric ((B : V →L[ℝ] W).comp E)
      ((B : V →L[ℝ] W).comp J + C.comp E) =
      (B : V →L[ℝ] W).comp ((metric E J).comp (B : V →L[ℝ] W).adjoint) := by
  unfold metric
  rw [horizontal_moving_frame E J hE B C]
  simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

end Drk.FPL.EvaluationHorizontalJet
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
