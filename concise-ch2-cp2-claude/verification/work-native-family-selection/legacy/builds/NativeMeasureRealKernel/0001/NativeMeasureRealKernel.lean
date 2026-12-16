import NativeMeasureRealReturn
import NativeMeasureIntegral
import NativeRealKernel

/-! Full real-carrier comparison for every dimension and degree, including
degrees zero and one. Both implications compare the actual integral graph
pointwise, independently of the obstruction at higher degrees. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Concise.NativeMeasureReal
open MeasureTheory NativeMeasure
open NativeRealKernel (Vec dot kernel Reproduction)
open NativeCauchyComplexEquivalence (readout)
open Drk.FPL.RealHomogeneousPowerObstruction (ambientKernel)
open FourFamilySelection (Reproduces)
variable {ι Ω : Type*} {m : Nat}

def row (σ : Fin m ≃ ι) (x : ι → ℝ) : Vec m := fun i => ofReal (x (σ i))

theorem row_real (σ : Fin m ≃ ι) (x : ι → ℝ) : NativeRealKernel.Real (row σ x) :=
  fun _ => ofReal_fixed _

def unrow (σ : Fin m ≃ ι) (x : Vec m) : ι → ℝ := fun i => (readout (x (σ.symm i))).re

theorem row_unrow (σ : Fin m ≃ ι) (x : Vec m) (h : NativeRealKernel.Real x) :
    row σ (unrow σ x)=x := by
  funext i
  rw [row,unrow,σ.symm_apply_apply]
  exact ofReal_readout (h i)

theorem unrow_row (σ : Fin m ≃ ι) (x : ι → ℝ) : unrow σ (row σ x)=x := by
  funext i
  rw [unrow,row,σ.apply_symm_apply,readout_ofReal,Complex.ofReal_re]

def rowEquiv (σ : Fin m ≃ ι) : (ι → ℝ) ≃ {x : Vec m // NativeRealKernel.Real x} where
  toFun x := ⟨row σ x,row_real σ x⟩
  invFun x := unrow σ x.val
  left_inv := unrow_row σ
  right_inv x := Subtype.ext (row_unrow σ x.val x.property)

theorem lift_fin_dot (x y : Fin m → ℝ) :
    ofReal (∑ i, x i*y i)=dot (fun i => ofReal (x i)) (fun i => ofReal (y i)) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty,ofReal_zero]
    rfl
  | succ m ih =>
    rw [Fin.sum_univ_succ,ofReal_add,ofReal_mul,ih (fun i => x i.succ) (fun i => y i.succ)]
    rfl

variable [Fintype ι]

theorem lift_dot (σ : Fin m ≃ ι) (x y : ι → ℝ) :
    ofReal (∑ i, x i*y i)=dot (row σ x) (row σ y) := by
  rw [← Equiv.sum_comp σ (fun i => x i*y i)]
  exact lift_fin_dot (fun i => x (σ i)) (fun i => y (σ i))

theorem lift_kernel (σ : Fin m ≃ ι) (p : Nat) (x y : ι → ℝ) :
    ofReal (ambientKernel p x y)=kernel p (row σ x) (row σ y) := by
  rw [ambientKernel,ofReal_pow,lift_dot σ]
  rfl

variable [MeasurableSpace Ω]

theorem integral_iff (σ : Fin m ≃ ι) (p : Nat) (μ : Measure Ω)
    (label : Ω → ι → ℝ) (x y : ι → ℝ) :
    (sampling μ).eval (fun z => kernel p (row σ x) (row σ (label z)) *
      kernel p (row σ (label z)) (row σ y)) (kernel p (row σ x) (row σ y)) ↔
    Integrable (fun z => ambientKernel p x (label z)*ambientKernel p (label z) y) μ ∧
    (∫ z, ambientKernel p x (label z)*ambientKernel p (label z) y ∂μ)=ambientKernel p x y := by
  have h := eval_real_iff μ (fun z => ambientKernel p x (label z)*ambientKernel p (label z) y)
    (ambientKernel p x y)
  simp only [ofReal_mul,lift_kernel σ] at h
  exact h

theorem reproduction_iff (σ : Fin m ≃ ι) (p : Nat) (μ : Measure Ω) (label : Ω → ι → ℝ) :
    Reproduces (ambientKernel p) (fun a b => a*b) μ label ↔
    Reproduction (sampling μ) p (fun z => row σ (label z)) := by
  constructor
  · intro h
    refine ⟨fun z => row_real σ (label z),?_⟩
    intro x y hx hy
    have hr := (integral_iff σ p μ label (unrow σ x) (unrow σ y)).mpr (h _ _)
    rw [row_unrow σ x hx,row_unrow σ y hy] at hr
    exact hr
  · intro h x y
    exact (integral_iff σ p μ label x y).mp (h.2 _ _ (row_real σ x) (row_real σ y))

theorem no_reproduction {n : Nat} (σ : Fin (n+2) ≃ ι) (p : Nat) (hp : 2≤p)
    (μ : Measure Ω) (label : Ω → ι → ℝ) :
    ¬ Reproduces (ambientKernel p) (fun a b => a*b) μ label :=
  fun h => NativeRealKernel.no_reproduction (sampling μ) p hp _
    ((reproduction_iff σ p μ label).mp h)

end Concise.NativeMeasureReal
