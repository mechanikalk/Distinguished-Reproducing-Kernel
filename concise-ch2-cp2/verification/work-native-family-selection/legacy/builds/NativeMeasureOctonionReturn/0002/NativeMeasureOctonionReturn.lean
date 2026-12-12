import NativeMeasureOctonionSampling
import NativeOctonionExclusion

/-! Consequences for the original compact convolution proposal. The
contradiction comes from the native common-sampler calculation applied
after transport of the full ordered product. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Concise.NativeMeasureOctonion
open MeasureTheory
open NativeMeasure (sampling)
open Drk.FPL.OctonionicBoundaryObstruction
open Drk.FPL.OctonionicWeightedCubicMeasure (kernel)
open Drk.FPL.OctonionicConvolutionReturn (compactProposal)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (label : Ω → Horizontal)

theorem no_positive_reproduction
    (hi : ∀ p q, Integrable (fun z => octMul (kernel p (label z)) (kernel (label z) q)) μ)
    (hr : ∀ p q, (∫ z, octMul (kernel p (label z)) (kernel (label z) q) ∂μ)=kernel p q) :
    False :=
  NativeOctonion.no_full (sampling μ) (fun z => lift (label z)) (fun z => lift_real (label z))
    (full_reproduction μ label hi hr)

variable {State : Type v} (kernelIn : State → Horizontal → Horizontal → Horizontal)
  (extra : State → Prop) (next : State → State)
  (D : (compactProposal μ label kernelIn extra next).AdmittedDomain)

theorem no_compact_transition (s t : State) : ¬ D.Transition s t :=
  fun h => NativeOctonion.no_full (sampling μ) (fun z => lift (label z)) (fun z => lift_real (label z))
    (transition_reproduction μ label kernelIn extra next D h)

theorem compact_admitted_empty (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p,hp,h⟩ := D.prior hs
  exact no_compact_transition μ label kernelIn extra next D p s ⟨hp,h,hs⟩

theorem no_compact_branch : ¬ D.ReproductiveBranch := by
  intro h
  obtain ⟨s,hs⟩ := h.nonempty
  exact compact_admitted_empty μ label kernelIn extra next D s hs

end Concise.NativeMeasureOctonion
