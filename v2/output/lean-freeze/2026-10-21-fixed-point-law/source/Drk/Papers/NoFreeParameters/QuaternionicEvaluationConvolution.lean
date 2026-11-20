import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelConvolution
import Drk.Papers.NoFreeParameters.EvaluationKernelReproduction
import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicEvaluation
import Drk.Papers.NoFreeParameters.QuaternionicCompactRecentring

/-!
The existing quaternionic feature evaluation supplies its full real operator
kernel E_p E_q*. Evaluating an ordered operator convolution at 1 recovers
exactly the quaternion-valued norm-cubic convolution under the SAME measure
and sampling labels. The kernel identification is calculated by the existing
adjoint theorem, rather than assumed as an extra realization hypothesis.

Consequently this actual evaluation kernel cannot have a transition of the
existing guarded carried-kernel convolution action. No new proposal, datum
field, scalarization rule, integrability assumption or reproduction premise
is added to that endpoint. This concerns the specified feature evaluation;
it does not identify every quaternionic kernel with this one.

The final endpoints also treat an unspecified maintained quaternionic kernel.
They use exactly three existing geometric proof inputs: continuity of each
row, the normalized whole origin row, and the full rho3 recentering cocycle.
The existing classifier determines the formula, while the SAME actual guarded
transition supplies integrability and reproduction. Those three geometric
laws are not asserted for an arbitrary closure proposal.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
namespace Drk.FPL.QuaternionicEvaluationConvolution

open Quaternion MeasureTheory Drk.DRK
open QuaternionicWeightedCubicEvaluation (evaluation)
open QuaternionicWeightedCubicAudit (kernel)

/-- The actual evaluation-adjoint composition in the existing real metric. -/
-- Review role: SUPPORT | QuaternionicEvaluationConvolution.operatorKernel
def operatorKernel (p q : ℍ) : ℍ →L[ℝ] ℍ :=
  EvaluationKernelReproduction.kernel evaluation p q

/-- The existing feature contraction supplies every quaternionic coefficient. -/
-- Review role: BRIDGE | QuaternionicEvaluationConvolution.operatorKernel_apply
theorem operatorKernel_apply (p q v : ℍ) : operatorKernel p q v = kernel p q * v :=
  QuaternionicWeightedCubicEvaluation.evaluation_contraction p q v

-- Review role: SUPPORT | QuaternionicEvaluationConvolution.operatorKernel_nonzero
theorem operatorKernel_nonzero : operatorKernel ≠ 0 := by
  intro h
  have h0 := congrArg (fun K : ℍ → ℍ → (ℍ →L[ℝ] ℍ) => K 0 0 1) h
  simp [operatorKernel_apply, QuaternionicWeightedCubicAudit.kernel_zero_left] at h0

/-- Evaluation at the quaternionic unit commutes with the Bochner integral.
Both integrability and the full ordered value identity are inherited. -/
-- Review role: BRIDGE | QuaternionicEvaluationConvolution.coefficient_reproduction
theorem coefficient_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ℍ) (p q : ℍ)
    (hi : Integrable (fun x => operatorKernel p (label x) ∘L
      operatorKernel (label x) q) μ)
    (hr : (∫ x, operatorKernel p (label x) ∘L operatorKernel (label x) q ∂μ) =
      operatorKernel p q) :
    Integrable (fun x => kernel p (label x) * kernel (label x) q) μ ∧
      (∫ x, kernel p (label x) * kernel (label x) q ∂μ) = kernel p q := by
  let L := ContinuousLinearMap.apply ℝ ℍ (1 : ℍ)
  refine ⟨?_, ?_⟩
  · simpa only [L, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      operatorKernel_apply, mul_one] using L.integrable_comp hi
  · simpa only [L, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      operatorKernel_apply, mul_one, hr] using L.integral_comp_comm hi

/-- The three existing probes already exclude reproduction of the actual
operator kernel. Finite Gram positivity of this kernel is unaffected. -/
-- Review role: MAIN | QuaternionicEvaluationConvolution.no_operator_reproduction
theorem no_operator_reproduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ℍ)
    (hi : ∀ a b : Fin 3, Integrable (fun x =>
      operatorKernel (QuaternionicCubicMeasureObstruction.probe a) (label x) ∘L
      operatorKernel (label x) (QuaternionicCubicMeasureObstruction.probe b)) μ)
    (hr : ∀ a b : Fin 3, (∫ x,
      operatorKernel (QuaternionicCubicMeasureObstruction.probe a) (label x) ∘L
      operatorKernel (label x) (QuaternionicCubicMeasureObstruction.probe b) ∂μ) =
        operatorKernel (QuaternionicCubicMeasureObstruction.probe a)
          (QuaternionicCubicMeasureObstruction.probe b)) : False := by
  have h a b := coefficient_reproduction μ label
    (QuaternionicCubicMeasureObstruction.probe a) (QuaternionicCubicMeasureObstruction.probe b)
    (hi a b) (hr a b)
  exact QuaternionicWeightedCubicAudit.no_positive_reproducing_measure μ label
    (fun a b => (h a b).1) (fun a b => (h a b).2)

variable {Ω State : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (label : Ω → ℍ)
    (kernelIn : State → ℍ → ℍ → (ℍ →L[ℝ] ℍ))
    (extra : State → Prop) (next : State → State)

/-- The SAME actual transition supplies both analytic hypotheses above. -/
-- Review role: MAIN | QuaternionicEvaluationConvolution.no_transition
theorem no_transition
    (D : (CarriedKernelConvolution.proposal operatorKernel operatorKernel_nonzero
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    operatorKernel operatorKernel_nonzero μ label (fun A B => A ∘L B)
    kernelIn extra next D h
  exact no_operator_reproduction μ label
    (fun a b => hi (QuaternionicCubicMeasureObstruction.probe a)
      (QuaternionicCubicMeasureObstruction.probe b))
    (fun a b => congrFun (congrFun hr (QuaternionicCubicMeasureObstruction.probe a))
      (QuaternionicCubicMeasureObstruction.probe b))

/-- No separate kernel identification, integrability or reproduction is
supplied for a branch of this already-defined convolution action. -/
-- Review role: MAIN | QuaternionicEvaluationConvolution.no_branch
theorem no_branch
    (D : (CarriedKernelConvolution.proposal operatorKernel operatorKernel_nonzero
      μ label (fun A B => A ∘L B) kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition μ label kernelIn extra next D s t ht

private theorem nonzero_of_origin_row (K : ℍ → ℍ → ℍ)
    (hzero : ∀ r, K 0 r = 1) : K ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp only [hzero, Pi.zero_apply] at h0
  exact one_ne_zero h0

section ClassifiedKernel

open QuaternionicCompactRecentring

variable (K : ℍ → ℍ → ℍ)
    (hcontinuous : ∀ q, Continuous (K q))
    (hzero : ∀ r, K 0 r = 1)
    (htransport : ∀ a q r, denominator a q ≠ 0 → denominator a r ≠ 0 →
      rho3 (denominator a q) * K (recentre a q) (recentre a r) *
        star (rho3 (denominator a r)) = radial a ^ 3 • K q r)
include hcontinuous htransport

/-- Exactly three geometric proof inputs classify the SAME maintained K.
Its actual transition supplies the two analytic inputs, with no separate
formula, integrability or reproduction hypothesis. -/
-- Review role: MAIN | QuaternionicEvaluationConvolution.no_transition_of_recentring
theorem no_transition_of_recentring
    (inputK : State → ℍ → ℍ → ℍ)
    (D : (CarriedKernelConvolution.proposal K (nonzero_of_origin_row K hzero)
      μ label (fun a b => a * b) inputK extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi, hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    K (nonzero_of_origin_row K hzero) μ label (fun a b => a * b) inputK extra next D h
  exact no_reproducing_kernel K hcontinuous hzero htransport μ label
    (fun a b => hi (QuaternionicCubicMeasureObstruction.probe a)
      (QuaternionicCubicMeasureObstruction.probe b))
    (fun a b => congrFun (congrFun hr (QuaternionicCubicMeasureObstruction.probe a))
      (QuaternionicCubicMeasureObstruction.probe b))

/-- No branch of the existing convolution constructor can obey all three
geometric laws on its internally carried, maintained quaternionic kernel. -/
-- Review role: MAIN | QuaternionicEvaluationConvolution.no_branch_of_recentring
theorem no_branch_of_recentring
    (inputK : State → ℍ → ℍ → ℍ)
    (D : (CarriedKernelConvolution.proposal K (nonzero_of_origin_row K hzero)
      μ label (fun a b => a * b) inputK extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition_of_recentring μ label extra next K hcontinuous hzero htransport
    inputK D s t ht

end ClassifiedKernel

end Drk.FPL.QuaternionicEvaluationConvolution
