import Drk.Papers.NoFreeParameters.QuaternionicEvaluationConvolution
import Drk.Papers.NoFreeParameters.EvaluationNullspaceTransport

/-!
Remove the choice of real value frames from the existing quaternionic
evaluation-convolution obstruction. At every label, an arbitrary real
orthogonal identification may act on the entire four-dimensional value
fiber. The evaluation and its actual adjoint calculate the transformed
operator kernel. Its internal value frames cancel in the ordered convolution;
fixed endpoint identifications then recover the same full quaternion product.

Thus no normalized origin row or literal rho3 cocycle in the new value frames
is required. The SAME measure and the same guarded convolution action are
retained. This covers all such frame presentations of the specified feature
evaluation, without asserting that every quaternionic evaluation belongs to
that class or that its frame identifications are independently selectable in
a full DRK realization. The final endpoint derives the value frames from
equal evaluation nullspaces and the same cubic scalar coisometry; these two
inputs are kept explicit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
namespace Drk.FPL.EvaluationNullspaceTransport
variable {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
/-- Equal evaluation nullspaces and the SAME nonzero scalar coisometry determine
a unique orthogonal value identification. The proof constructs it as
`d⁻¹ • F.comp E.adjoint`, with inverse `d⁻¹ • E.comp F.adjoint`. -/
-- Review role: MAIN | EvaluationNullspaceTransport.unique_value_frame
theorem unique_value_frame (E : H →L[ℝ] V) (F : H →L[ℝ] W)
    (d : ℝ) (hd : d ≠ 0)
    (hE : E.comp E.adjoint = d • ContinuousLinearMap.id ℝ V)
    (hF : F.comp F.adjoint = d • ContinuousLinearMap.id ℝ W)
    (hnull : ∀ v, E v = 0 ↔ F v = 0) :
    ∃! A : V ≃ₗᵢ[ℝ] W, ∀ v, F v = A (E v) := by
  have he (v : V) : E (E.adjoint v) = d • v :=
    congrArg (fun T : V →L[ℝ] V => T v) hE
  have hf (w : W) : F (F.adjoint w) = d • w :=
    congrArg (fun T : W →L[ℝ] W => T w) hF
  have hg (x : H) : E.adjoint (E x) = F.adjoint (F x) := by
    have hh := congrArg (fun T : H →L[ℝ] H => d • T x)
      (normalizedEnergy_eq_of_nullspace E F d d hd hd hE hF hnull)
    simpa only [normalizedEnergy, ReproductiveAdjointCovariance.gram,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      smul_smul, mul_inv_cancel₀ hd, one_smul] using hh
  let a : V →L[ℝ] W := d⁻¹ • F.comp E.adjoint
  let b : W →L[ℝ] V := d⁻¹ • E.comp F.adjoint
  have hba (v : V) : b (a v) = v := by
    change d⁻¹ • E (F.adjoint (d⁻¹ • F (E.adjoint v))) = v
    rw [map_smul, map_smul, ← hg, he, he]
    simp [smul_smul, hd]
  have hab (w : W) : a (b w) = w := by
    change d⁻¹ • F (E.adjoint (d⁻¹ • E (F.adjoint w))) = w
    rw [map_smul, map_smul, hg, hf, hf]
    simp [smul_smul, hd]
  have ha : a.adjoint = b := by
    simp [a, b, ContinuousLinearMap.adjoint_comp]
  have hnorm : ∀ v, ‖a v‖ = ‖v‖ := by
    apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self a).mpr
    rw [ha]
    ext v
    exact hba v
  let A : V ≃ₗᵢ[ℝ] W :=
    { a.toLinearMap with
      invFun := b
      left_inv := hba
      right_inv := hab
      norm_map' := hnorm }
  have hinter (v : H) : F v = A (E v) := by
    change F v = d⁻¹ • F (E.adjoint (E v))
    rw [hg, hf, smul_smul, inv_mul_cancel₀ hd, one_smul]
  refine ⟨A, hinter, ?_⟩
  intro B hB
  ext v
  have hpre : E (d⁻¹ • E.adjoint v) = v := by
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [← hpre, ← hB, ← hinter]
end Drk.FPL.EvaluationNullspaceTransport

namespace Drk.FPL.QuaternionicEvaluationFrameReturn

open Quaternion MeasureTheory Drk.DRK
open QuaternionicWeightedCubicEvaluation (Carrier)

variable (A : ℍ → ℍ ≃ₗᵢ[ℝ] ℍ)

/-- The entire real value fiber changes frame on the SAME feature carrier. -/
-- Review role: SUPPORT | QuaternionicEvaluationFrameReturn.evaluation
def evaluation (q : ℍ) : Carrier →L[ℝ] ℍ :=
  (A q : ℍ →L[ℝ] ℍ) ∘L QuaternionicWeightedCubicEvaluation.evaluation q

/-- The transformed kernel is calculated from evaluation and its real adjoint. -/
-- Review role: SUPPORT | QuaternionicEvaluationFrameReturn.operatorKernel
def operatorKernel (p q : ℍ) : ℍ →L[ℝ] ℍ :=
  EvaluationKernelReproduction.kernel (evaluation A) p q

/-- No quaternionic linearity, scalar phase, or chosen invariant line is used. -/
-- Review role: BRIDGE | QuaternionicEvaluationFrameReturn.operatorKernel_apply
theorem operatorKernel_apply (p q v : ℍ) :
    operatorKernel A p q v = A p
      (QuaternionicWeightedCubicAudit.kernel p q * (A q).symm v) := by
  simp only [operatorKernel, EvaluationKernelReproduction.kernel, evaluation,
    ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    ContinuousLinearMap.comp_apply, QuaternionicWeightedCubicEvaluation.evaluation_contraction]
  rfl

/-- These changes of value frame preserve every actual evaluation nullspace. -/
-- Review role: MAIN | QuaternionicEvaluationFrameReturn.evaluation_zero_iff
theorem evaluation_zero_iff (q : ℍ) (v : Carrier) :
    evaluation A q v = 0 ↔ QuaternionicWeightedCubicEvaluation.evaluation q v = 0 := by
  change A q (QuaternionicWeightedCubicEvaluation.evaluation q v) = 0 ↔ _
  exact (A q).map_eq_zero_iff

/-- The actual cubic diagonal is also unchanged in the full value fiber. -/
-- Review role: MAIN | QuaternionicEvaluationFrameReturn.operatorKernel_diagonal
theorem operatorKernel_diagonal (q v : ℍ) :
    operatorKernel A q q v = (1 + normSq q)^3 • v := by
  rw [operatorKernel_apply, QuaternionicWeightedCubicAudit.diagonal,
    Quaternion.coe_mul_eq_smul, map_smul, LinearIsometryEquiv.apply_symm_apply]

-- Review role: SUPPORT | QuaternionicEvaluationFrameReturn.operatorKernel_nonzero
theorem operatorKernel_nonzero : operatorKernel A ≠ 0 := by
  intro h
  have h0 := congrArg (fun K : ℍ → ℍ → (ℍ →L[ℝ] ℍ) => K 0 0 1) h
  simp [operatorKernel_diagonal] at h0

private theorem coefficient_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ℍ) (p q : ℍ)
    (hi : Integrable (fun x => operatorKernel A p (label x) ∘L
      operatorKernel A (label x) q) μ)
    (hr : (∫ x, operatorKernel A p (label x) ∘L operatorKernel A (label x) q ∂μ) =
      operatorKernel A p q) :
    Integrable (fun x => QuaternionicWeightedCubicAudit.kernel p (label x) *
      QuaternionicWeightedCubicAudit.kernel (label x) q) μ ∧
      (∫ x, QuaternionicWeightedCubicAudit.kernel p (label x) *
        QuaternionicWeightedCubicAudit.kernel (label x) q ∂μ) =
          QuaternionicWeightedCubicAudit.kernel p q := by
  let L : (ℍ →L[ℝ] ℍ) →L[ℝ] ℍ :=
    ((A p).symm : ℍ →L[ℝ] ℍ) ∘L ContinuousLinearMap.apply ℝ ℍ (A q 1)
  have hproduct (x : Ω) :
      L (operatorKernel A p (label x) ∘L operatorKernel A (label x) q) =
        QuaternionicWeightedCubicAudit.kernel p (label x) *
          QuaternionicWeightedCubicAudit.kernel (label x) q := by
    simp [L, operatorKernel_apply]
  have hvalue : L (operatorKernel A p q) = QuaternionicWeightedCubicAudit.kernel p q := by
    simp [L, operatorKernel_apply]
  refine ⟨?_, ?_⟩
  · simpa only [hproduct] using L.integrable_comp hi
  · simpa only [hproduct, hr, hvalue] using L.integral_comp_comm hi

/-- Arbitrary real orthogonal value frames cancel at the sampled label.
Only the SAME three original probes and SAME measure are used. -/
-- Review role: MAIN | QuaternionicEvaluationFrameReturn.no_operator_reproduction
theorem no_operator_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ℍ)
    (hi : ∀ a b : Fin 3, Integrable (fun x =>
      operatorKernel A (QuaternionicCubicMeasureObstruction.probe a) (label x) ∘L
      operatorKernel A (label x) (QuaternionicCubicMeasureObstruction.probe b)) μ)
    (hr : ∀ a b : Fin 3, (∫ x,
      operatorKernel A (QuaternionicCubicMeasureObstruction.probe a) (label x) ∘L
      operatorKernel A (label x) (QuaternionicCubicMeasureObstruction.probe b) ∂μ) =
        operatorKernel A (QuaternionicCubicMeasureObstruction.probe a)
          (QuaternionicCubicMeasureObstruction.probe b)) : False := by
  have h a b := coefficient_reproduction A μ label
    (QuaternionicCubicMeasureObstruction.probe a) (QuaternionicCubicMeasureObstruction.probe b)
    (hi a b) (hr a b)
  exact QuaternionicWeightedCubicAudit.no_positive_reproducing_measure μ label
    (fun a b => (h a b).1) (fun a b => (h a b).2)

variable {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (ℍ →L[ℝ] ℍ))
    (extra : State → Prop) (next : State → State)

/-- The actual transition supplies both analytic inputs, in the chosen frames. -/
-- Review role: MAIN | QuaternionicEvaluationFrameReturn.no_transition
theorem no_transition
    (D : (CarriedKernelConvolution.proposal (operatorKernel A) (operatorKernel_nonzero A)
      μ label (fun S T => S ∘L T) kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    (operatorKernel A) (operatorKernel_nonzero A) μ label (fun S T => S ∘L T)
    kernelIn extra next D h
  exact no_operator_reproduction A μ label
    (fun a b => hi (QuaternionicCubicMeasureObstruction.probe a)
      (QuaternionicCubicMeasureObstruction.probe b))
    (fun a b => congrFun (congrFun hr (QuaternionicCubicMeasureObstruction.probe a))
      (QuaternionicCubicMeasureObstruction.probe b))

/-- This obstruction is independent of the chosen real value frames. -/
-- Review role: MAIN | QuaternionicEvaluationFrameReturn.no_branch
theorem no_branch
    (D : (CarriedKernelConvolution.proposal (operatorKernel A) (operatorKernel_nonzero A)
      μ label (fun S T => S ∘L T) kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition A μ label kernelIn extra next D s t ht

private theorem kernel_nonzero_of_diagonal
    (F : ℍ → Carrier →L[ℝ] ℍ)
    (hdiag : ∀ q, (F q).comp (F q).adjoint =
      (1 + normSq q)^3 • ContinuousLinearMap.id ℝ ℍ) :
    EvaluationKernelReproduction.kernel F ≠ 0 := by
  intro h
  have hh := congrArg (fun K : ℍ → ℍ → (ℍ →L[ℝ] ℍ) => K 0 0 1) h
  have h0 := congrArg (fun T : ℍ →L[ℝ] ℍ => T 1) (hdiag 0)
  change F 0 ((F 0).adjoint 1) = 0 at hh
  simp at h0
  exact one_ne_zero (h0.symm.trans hh)

/-- Same nullspaces on the SAME feature carrier and the calculated cubic
scalar coisometry supply all value frames uniquely. Thus no given frame,
normalized origin row, or recentering law is a premise of this endpoint.
Both nullspace and coisometry inputs remain explicit construction hypotheses. -/
-- Review role: MAIN | QuaternionicEvaluationFrameReturn.no_branch_of_nullspaces
theorem no_branch_of_nullspaces
    (F : ℍ → Carrier →L[ℝ] ℍ)
    (hdiag : ∀ q, (F q).comp (F q).adjoint =
      (1 + normSq q)^3 • ContinuousLinearMap.id ℝ ℍ)
    (hnull : ∀ q v, QuaternionicWeightedCubicEvaluation.evaluation q v = 0 ↔ F q v = 0)
    (D : (CarriedKernelConvolution.proposal (EvaluationKernelReproduction.kernel F)
      (kernel_nonzero_of_diagonal F hdiag)
      μ label (fun S T => S ∘L T) kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  have hex (q : ℍ) : ∃ A : ℍ ≃ₗᵢ[ℝ] ℍ,
      ∀ v, F q v = A (QuaternionicWeightedCubicEvaluation.evaluation q v) := by
    have hd : (1 + normSq q)^3 ≠ 0 := by
      have hn := Quaternion.normSq_nonneg (a := q)
      positivity
    have he : (QuaternionicWeightedCubicEvaluation.evaluation q).comp
        (QuaternionicWeightedCubicEvaluation.evaluation q).adjoint =
        (1 + normSq q)^3 • ContinuousLinearMap.id ℝ ℍ := by
      apply ContinuousLinearMap.ext
      intro v
      exact QuaternionicWeightedCubicEvaluation.evaluation_diagonal q v
    exact (EvaluationNullspaceTransport.unique_value_frame
      (QuaternionicWeightedCubicEvaluation.evaluation q) (F q)
      ((1 + normSq q)^3) hd he (hdiag q) (hnull q)).exists
  choose A hA using hex
  have hF : F = evaluation A := by
    funext q
    apply ContinuousLinearMap.ext
    intro v
    exact hA q v
  subst F
  exact no_branch A μ label kernelIn extra next D

end Drk.FPL.QuaternionicEvaluationFrameReturn
