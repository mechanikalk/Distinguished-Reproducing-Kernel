import SelbergZeta.IntegralKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
Commutativity of invariant integral kernels on a weakly symmetric measured space.
Operator commutativity is deduced with explicit Fubini integrability conditions.
This does not address the paper's invariant differential-operator argument.
-/

noncomputable section

open MeasureTheory

namespace SelbergZeta

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

def kernelComp (μ : Measure X) (k l : X → X → ℂ) (x y : X) : ℂ :=
  ∫ z, k x z * l z y ∂μ

theorem kernelComp_invariant [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ] {k l : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) (hl : IsPointPairInvariant (G := G) l) :
    IsPointPairInvariant (G := G) (kernelComp μ k l) := by
  intro g x y
  have h := integral_smul_eq_self (μ := μ) (g := g)
    (fun z ↦ k (g • x) z * l z (g • y))
  simpa only [kernelComp, hk g, hl g] using h.symm

theorem kernelComp_comm_of_weak_symmetry [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ] (τ : X ≃ᵐ X)
    (hτ : MeasurePreserving τ μ μ)
    (hweak : ∀ x y : X, ∃ g : G, g • x = τ y ∧ g • y = τ x)
    {k l : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) (hl : IsPointPairInvariant (G := G) l) :
    kernelComp μ k l = kernelComp μ l k := by
  funext x y
  rw [← invariantKernel_weak_symmetry τ hweak (kernelComp_invariant μ hk hl) x y]
  unfold kernelComp
  rw [← hτ.integral_comp' (fun z ↦ k (τ y) z * l z (τ x))]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [invariantKernel_weak_symmetry τ hweak hk z y,
    invariantKernel_weak_symmetry τ hweak hl x z, mul_comm]

theorem integralOperator_comp_eq (μ : Measure X) [SFinite μ]
    (k l : X → X → ℂ) (f : X → ℂ) (x : X)
    (hint : Integrable (fun q : X × X ↦ k x q.1 * l q.1 q.2 * f q.2) (μ.prod μ)) :
    integralOperator μ k (integralOperator μ l f) x =
      integralOperator μ (kernelComp μ k l) f x := by
  calc
    _ = ∫ z, ∫ y, k x z * l z y * f y ∂μ ∂μ := by
      unfold integralOperator
      apply integral_congr_ae
      filter_upwards [] with z
      simpa only [mul_assoc] using
        (integral_const_mul (k x z) (fun y ↦ l z y * f y)).symm
    _ = ∫ y, ∫ z, k x z * l z y * f y ∂μ ∂μ := integral_integral_swap hint
    _ = _ := by
      unfold integralOperator kernelComp
      apply integral_congr_ae
      filter_upwards [] with y
      exact integral_mul_const (f y) (fun z ↦ k x z * l z y)

theorem integralOperator_comm_of_weak_symmetry [MeasurableConstSMul G X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] (τ : X ≃ᵐ X)
    (hτ : MeasurePreserving τ μ μ)
    (hweak : ∀ x y : X, ∃ g : G, g • x = τ y ∧ g • y = τ x)
    {k l : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) (hl : IsPointPairInvariant (G := G) l)
    (f : X → ℂ) (x : X)
    (hkl : Integrable (fun q : X × X ↦ k x q.1 * l q.1 q.2 * f q.2) (μ.prod μ))
    (hlk : Integrable (fun q : X × X ↦ l x q.1 * k q.1 q.2 * f q.2) (μ.prod μ)) :
    integralOperator μ k (integralOperator μ l f) x =
      integralOperator μ l (integralOperator μ k f) x := by
  rw [integralOperator_comp_eq μ k l f x hkl, integralOperator_comp_eq μ l k f x hlk,
    kernelComp_comm_of_weak_symmetry μ τ hτ hweak hk hl]

end SelbergZeta
