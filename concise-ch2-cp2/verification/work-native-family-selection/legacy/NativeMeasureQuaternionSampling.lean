import NativeMeasureQuaternion
import NativeQuaternionSampling

/-! The original measure and all original labels are retained. Full
quaternion reproduction implies all four component equations in a single
native sampling relation. No restriction to any probe plane occurs. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeMeasureQuaternion
open Quaternion MeasureTheory
open NativeMeasure
open NativeQuaternion (Vec Evaluates FullReproduction)
open Drk.FPL.QuaternionicCompactFrameRestriction (ambientKernel)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι] {m : Nat}

def reL : ℍ →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ (-1) 0 (-1),Quaternion.continuous_re⟩
def iL : ℍ →L[ℝ] ℝ := ⟨QuaternionAlgebra.imIₗ (-1) 0 (-1),Quaternion.continuous_imI⟩
def jL : ℍ →L[ℝ] ℝ := ⟨QuaternionAlgebra.imJₗ (-1) 0 (-1),Quaternion.continuous_imJ⟩
def kL : ℍ →L[ℝ] ℝ := ⟨QuaternionAlgebra.imKₗ (-1) 0 (-1),Quaternion.continuous_imK⟩

theorem lift_integral (μ : Measure Ω) {f : Ω → ℍ} {a : ℍ}
    (hi : Integrable f μ) (hr : (∫ x, f x ∂μ)=a) :
    Evaluates (sampling μ) (fun x => liftQ (f x)) (liftQ a) :=
  ⟨eval_component μ reL hi hr,eval_component μ iL hi hr,
   eval_component μ jL hi hr,eval_component μ kL hi hr⟩

theorem lift_return (μ : Measure Ω) (sample : Ω → ι → ℍ) (σ : Fin m ≃ ι) (p q : ι → ℍ)
    (hi : Integrable (fun x => ambientKernel p (sample x)*ambientKernel (sample x) q) μ)
    (hr : (∫ x, ambientKernel p (sample x)*ambientKernel (sample x) q ∂μ)=ambientKernel p q) :
    Evaluates (sampling μ)
      (fun x => NativeQuaternion.product (row σ p) (row σ (sample x)) (row σ q))
      (NativeQuaternion.kernel (row σ p) (row σ q)) := by
  have h := lift_integral μ hi hr
  simp only [lift_product σ,lift_kernel σ] at h
  exact h

theorem lift_reproduction (μ : Measure Ω) (sample : Ω → ι → ℍ) (σ : Fin m ≃ ι)
    (hi : ∀ p q, Integrable (fun x => ambientKernel p (sample x)*ambientKernel (sample x) q) μ)
    (hr : ∀ p q, (∫ x, ambientKernel p (sample x)*ambientKernel (sample x) q ∂μ)=ambientKernel p q) :
    FullReproduction (sampling μ) (fun x => row σ (sample x)) := by
  refine ⟨fun x => row_real σ (sample x),?_⟩
  intro p q hp hq
  have h := lift_return μ sample σ (unrow σ p) (unrow σ q) (hi _ _) (hr _ _)
  rw [row_unrow σ p hp,row_unrow σ q hq] at h
  exact h

end Concise.NativeMeasureQuaternion
