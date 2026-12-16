import NativeMeasureOctonion
import NativeOctonionSampling

/-! The legacy ordered Bochner identity transfers to the native paired
sample at every real source pair, in all eight coordinates. -/
noncomputable section
set_option maxHeartbeats 2400000
namespace Concise.NativeMeasureOctonion
open NativeMeasure
open MeasureTheory Drk.DRK
open Drk.FPL.OctonionicBoundaryObstruction
open Drk.FPL.OctonionicWeightedCubicMeasure (kernel)
open Drk.FPL.OctonionicConvolutionReturn (compactProposal)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)

def component (i : Fin 7) : Horizontal →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : Vertical →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Vertical)

theorem eval_lift {g : Ω → Horizontal} {a : Horizontal}
    (hi : Integrable g μ) (hr : (∫ z, g z ∂μ)=a) :
    NativeOctonion.Eval (sampling μ) (fun z => lift (g z)) (lift a) :=
  ⟨eval_component μ (ContinuousLinearMap.fst ℝ ℝ Vertical) hi hr,
    fun i => eval_component μ (component i) hi hr⟩

variable (label : Ω → Horizontal)

theorem full_reproduction
    (hi : ∀ p q, Integrable (fun z => octMul (kernel p (label z)) (kernel (label z) q)) μ)
    (hr : ∀ p q, (∫ z, octMul (kernel p (label z)) (kernel (label z) q) ∂μ)=kernel p q) :
    NativeOctonion.FullReproduction (sampling μ) (fun z => lift (label z)) := by
  intro x y hx hy
  obtain ⟨p,rfl⟩ := (lift_range x).mpr hx
  obtain ⟨q,rfl⟩ := (lift_range y).mpr hy
  have he := eval_lift μ (hi p q) (hr p q)
  simp only [lift_ordered,lift_kernel] at he
  exact he

theorem transition_reproduction {State : Type v}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (next : State → State)
    (D : (compactProposal μ label kernelIn extra next).AdmittedDomain)
    {s t : State} (h : D.Transition s t) :
    NativeOctonion.FullReproduction (sampling μ) (fun z => lift (label z)) := by
  have hn : kernel ≠ 0 := (compactProposal μ label kernelIn extra next).kernel_ne_zero
  obtain ⟨hi,hr⟩ := CarriedKernelConvolution.reproduction_of_transition
    kernel hn μ label octMul kernelIn extra next D h
  exact full_reproduction μ label hi (fun p q => congrFun (congrFun hr p) q)

end Concise.NativeMeasureOctonion
