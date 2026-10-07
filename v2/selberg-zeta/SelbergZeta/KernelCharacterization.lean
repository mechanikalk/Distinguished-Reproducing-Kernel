import SelbergZeta.IntegralKernel
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The converse in (1.1), stated precisely: operator invariance first gives equality
of integrable kernel rows almost everywhere; continuity and a measure positive
on nonempty open sets then give pointwise invariance.
-/

noncomputable section

open MeasureTheory

namespace SelbergZeta

variable {G X : Type*} [Group G] [MulAction G X]
  [MeasurableSpace X] [MeasurableConstSMul G X]

theorem invariantOperator_row_pairing (μ : Measure X) [SMulInvariantMeasure G X μ]
    {k : X → X → ℂ} (hT : IsInvariantOperator (G := G) (integralOperator μ k))
    (g : G) (x : X) (f : X → ℂ) :
    (∫ y, k (g • x) (g • y) * f y ∂μ) = ∫ y, k x y * f y ∂μ := by
  have h := hT g (fun y ↦ f (g⁻¹ • y)) x
  simp only [integralOperator, inv_smul_smul] at h
  have hcv := integral_smul_eq_self (μ := μ) (g := g)
    (fun y ↦ k (g • x) y * f (g⁻¹ • y))
  simp only [inv_smul_smul] at hcv
  exact hcv.trans h.symm

theorem invariantOperator_kernel_ae (μ : Measure X) [SMulInvariantMeasure G X μ]
    {k : X → X → ℂ} (hT : IsInvariantOperator (G := G) (integralOperator μ k))
    (hint : ∀ x, Integrable (k x) μ) (g : G) (x : X) :
    (fun y ↦ k (g • x) (g • y)) =ᵐ[μ] k x := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((measurePreserving_smul g μ).integrable_comp_of_integrable (hint (g • x))) (hint x)
  intro A hA _
  have h := invariantOperator_row_pairing μ hT g x (A.indicator (fun _ ↦ 1))
  have h₁ : (fun y ↦ k (g • x) (g • y) * A.indicator (fun _ ↦ (1 : ℂ)) y) =
      A.indicator (fun y ↦ k (g • x) (g • y)) := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  have h₂ : (fun y ↦ k x y * A.indicator (fun _ ↦ (1 : ℂ)) y) =
      A.indicator (k x) := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [h₁, h₂, integral_indicator hA, integral_indicator hA] at h
  exact h

theorem invariantOperator_kernel_pointwise [TopologicalSpace X] [OpensMeasurableSpace X]
    [ContinuousConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    [μ.IsOpenPosMeasure] {k : X → X → ℂ}
    (hT : IsInvariantOperator (G := G) (integralOperator μ k))
    (hint : ∀ x, Integrable (k x) μ) (hcont : ∀ x, Continuous (k x)) :
    IsPointPairInvariant (G := G) k := by
  intro g x y
  have he := invariantOperator_kernel_ae μ hT hint g x
  have hfun : (fun y ↦ k (g • x) (g • y)) = k x :=
    ((hcont (g • x)).comp (continuous_const_smul g)).ae_eq_iff_eq μ (hcont x) |>.mp he
  exact congrFun hfun y

theorem integralOperator_invariant_iff [TopologicalSpace X] [OpensMeasurableSpace X]
    [ContinuousConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    [μ.IsOpenPosMeasure] {k : X → X → ℂ}
    (hint : ∀ x, Integrable (k x) μ) (hcont : ∀ x, Continuous (k x)) :
    IsInvariantOperator (G := G) (integralOperator μ k) ↔ IsPointPairInvariant (G := G) k :=
  ⟨fun hT ↦ invariantOperator_kernel_pointwise μ hT hint hcont, integralOperator_invariant μ⟩

end SelbergZeta
