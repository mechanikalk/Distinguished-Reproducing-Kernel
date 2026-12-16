import NativeMeasureQuaternionSampling
import NativeQuaternionObstruction
import Drk.Papers.NoFreeParameters.QuaternionicCandidateRuleExclusion

/-! The original homogeneous closure proposal is obstructed by the native
cubic argument. A single transition supplies the original integrability
guards and the ordered integral equations, for the same labels and measure. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeMeasureQuaternion
open Quaternion MeasureTheory
open NativeMeasure (sampling)
open Drk.FPL.QuaternionicCompactFrameRestriction (ambientKernel)
open Drk.FPL.QuaternionicCandidateRuleExclusion (homogeneousProposal homogeneous_kernel_nonzero)
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι] {State : Type w}
variable (μ : Measure Ω) (sample : Ω → ι → ℍ)

theorem no_homogeneous_reproduction (hdim : 2 ≤ Fintype.card ι)
    (hi : ∀ p q, Integrable (fun x => ambientKernel p (sample x)*ambientKernel (sample x) q) μ)
    (hr : ∀ p q, (∫ x, ambientKernel p (sample x)*ambientKernel (sample x) q ∂μ)=ambientKernel p q) :
    False := by
  let n := Fintype.card ι-2
  let σ : Fin (n+2) ≃ ι := (Fintype.equivFinOfCardEq (by unfold n; omega : Fintype.card ι=n+2)).symm
  exact NativeQuaternion.no_full_reproduction (sampling μ) (fun x => row σ (sample x))
    (lift_reproduction μ sample σ hi hr)

variable [Nonempty ι]
variable (kernelIn : State → (ι → ℍ) → (ι → ℍ) → ℍ)
  (extra : State → Prop) (next : State → State)

theorem no_transition (hdim : 2 ≤ Fintype.card ι)
    (D : (homogeneousProposal μ sample kernelIn extra next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  obtain ⟨hi,hr⟩ := Drk.DRK.CarriedKernelConvolution.reproduction_of_transition
    ambientKernel homogeneous_kernel_nonzero μ sample (fun a b => a*b) kernelIn extra next D h
  exact no_homogeneous_reproduction μ sample hdim hi
    (fun p q => congrFun (congrFun hr p) q)

theorem no_branch (hdim : 2 ≤ Fintype.card ι)
    (D : (homogeneousProposal μ sample kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s,hs⟩ := B.nonempty
  obtain ⟨t,ht⟩ := B.continues hs
  exact no_transition μ sample kernelIn extra next hdim D s t ht

end Concise.NativeMeasureQuaternion
