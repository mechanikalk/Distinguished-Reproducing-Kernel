import NativeMeasureSampling
import Drk.Papers.NoFreeParameters.RealHomogeneousPowerReturn

/-! Two supported probes inside the original ambient homogeneous profile.
The samples may have arbitrary remaining coordinates. Admission itself
supplies the common measure identities on these probes. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace Concise.NativeMeasure
open MeasureTheory
open NativeCompletedScalarAlgebra (Scalar)
open Drk.FPL.RealHomogeneousPowerObstruction (ambientKernel)
open Drk.FPL.RealHomogeneousPowerReturn (proposal ambientKernel_ne_zero)
open Drk.DRK.CarriedKernelConvolution (reproduction_of_transition)
variable {ι Ω State : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

def realProbe (i j : ι) (t : ℝ) : ι → ℝ := Pi.single i 1 + Pi.single j t

theorem real_left (p : ℕ) (i j : ι) (s : ℝ) (x : ι → ℝ) :
    ambientKernel p (realProbe i j s) x=(x i+s*x j)^p := by
  simp [ambientKernel,realProbe,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul]

theorem real_right (p : ℕ) (i j : ι) (t : ℝ) (x : ι → ℝ) :
    ambientKernel p x (realProbe i j t)=(x i+t*x j)^p := by
  simp [ambientKernel,realProbe,mul_add,Finset.sum_add_distrib,Pi.single_apply,mul_ite]
  rw [mul_comm]

theorem real_pair (p : ℕ) (i j : ι) (hij : i≠j) (s t : ℝ) :
    ambientKernel p (realProbe i j s) (realProbe i j t)=(1+s*t)^p := by
  rw [real_left]
  simp [realProbe,hij,hij.symm]

def PowerTests (p : ℕ) (μ : Measure Ω) (label : Ω → ι → ℝ) (i j : ι) : Prop :=
  ∀ s t : Scalar, NativeCauchyScalars.star s=s → NativeCauchyScalars.star t=t →
    (sampling μ).eval (fun x => (ofReal (label x i)+s*ofReal (label x j))^p *
      (ofReal (label x i)+t*ofReal (label x j))^p) ((1+s*t)^p)

theorem power_tests (p : ℕ) (μ : Measure Ω) (label : Ω → ι → ℝ) (i j : ι) (hij : i≠j)
    (hint : ∀ x y, Integrable (fun z =>
      ambientKernel p x (label z)*ambientKernel p (label z) y) μ)
    (hrep : ∀ x y, (∫ z, ambientKernel p x (label z)*ambientKernel p (label z) y ∂μ)=
      ambientKernel p x y) : PowerTests p μ label i j := by
  intro s t hs ht
  obtain ⟨r,rfl⟩ := (fixed_iff s).mp hs
  obtain ⟨u,rfl⟩ := (fixed_iff t).mp ht
  have h := eval_of_real_integral μ (hint (realProbe i j r) (realProbe i j u))
    (hrep (realProbe i j r) (realProbe i j u))
  rw [real_pair p i j hij] at h
  simp only [real_left,real_right,ofReal_mul,ofReal_pow,ofReal_add,ofReal_one] at h
  exact h

theorem power_tests_of_admitted (p : ℕ) (i j : ι) (hij : i≠j)
    (μ : Measure Ω) (label : Ω → ι → ℝ)
    (kernelIn : State → (ι → ℝ) → (ι → ℝ) → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal p i μ label kernelIn extra next).AdmittedDomain)
    {s : State} (hs : D.admitted s) : PowerTests p μ label i j := by
  obtain ⟨t,ht,hout⟩ := D.prior hs
  have h : D.Transition t s := ⟨ht,hout,hs⟩
  obtain ⟨hi,hr⟩ := reproduction_of_transition (ambientKernel p) (ambientKernel_ne_zero p i)
    μ label (fun a b => a*b) kernelIn extra next D h
  exact power_tests p μ label i j hij hi (fun x y => congrFun (congrFun hr x) y)

end Concise.NativeMeasure
