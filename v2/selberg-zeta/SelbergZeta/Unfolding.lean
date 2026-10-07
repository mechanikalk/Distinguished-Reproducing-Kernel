import SelbergZeta.IntegralKernel
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
Periodization and unfolding over a genuine measure-theoretic fundamental domain.
The absolute integral bound is derived from integrability on the covering space.
This is the scalar part of Selberg (1956), (2.1)--(2.3), before spectral theory.
-/

noncomputable section

open MeasureTheory
open scoped Pointwise

namespace SelbergZeta

variable {G X : Type*} [Group G] [MulAction G X]

def periodizedKernel (k : X → X → ℂ) (x y : X) : ℂ :=
  ∑' g : G, k x (g • y)

theorem periodizedKernel_right_invariant (k : X → X → ℂ) (g : G) (x y : X) :
    periodizedKernel (G := G) k x (g • y) = periodizedKernel (G := G) k x y := by
  simpa only [periodizedKernel, Equiv.coe_mulRight, mul_smul] using
    (Equiv.mulRight g).tsum_eq (fun h : G ↦ k x (h • y))

theorem periodizedKernel_left_invariant {k : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) (g : G) (x y : X) :
    periodizedKernel (G := G) k (g • x) y = periodizedKernel (G := G) k x y := by
  have h := (Equiv.mulLeft g).tsum_eq (fun h : G ↦ k (g • x) (h • y))
  simpa only [Equiv.coe_mulLeft, mul_smul, hk g, periodizedKernel] using h.symm

theorem periodizedKernel_invariant {k : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) :
    IsPointPairInvariant (G := G) (periodizedKernel (G := G) k) := by
  intro g x y
  rw [periodizedKernel_right_invariant, periodizedKernel_left_invariant hk]

variable [MeasurableSpace X] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ] {D : Set X}
    {E : Type*} [NormedAddCommGroup E]

theorem integrable_translate_on_domain {f : X → E} (hf : Integrable f μ) (g : G) :
    IntegrableOn (fun x ↦ f (g • x)) D μ :=
  ((measurePreserving_smul g μ).integrable_comp_of_integrable hf).integrableOn

variable [Countable G]

/-- Absolute integrability of a function on the covering space controls all translates. -/
theorem summable_integral_norm_translates (hD : IsFundamentalDomain G D μ)
    {f : X → E} (hf : Integrable f μ) :
    Summable fun g : G ↦ ∫ x in D, ‖f (g • x)‖ ∂μ := by
  have hf' : Integrable f (Measure.sum (fun g : G ↦ μ.restrict (g • D))) := by
    rwa [hD.sum_restrict]
  apply hf'.summable_integral.congr
  intro g
  simpa only [Set.image_smul] using
    (measurePreserving_smul g μ).setIntegral_image_emb
      (measurableEmbedding_const_smul g) (fun x ↦ ‖f x‖) D

variable [NormedSpace ℝ E]

/-- Unfolding, including the justified exchange of the infinite sum and integral. -/
theorem integral_periodization (hD : IsFundamentalDomain G D μ)
    {f : X → E} (hf : Integrable f μ) :
    (∫ x in D, (∑' g : G, f (g • x)) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_tsum_of_summable_integral_norm
    (fun g ↦ integrable_translate_on_domain μ hf g)
    (summable_integral_norm_translates μ hD hf)]
  exact (hD.integral_eq_tsum'' f hf).symm

/-- Acting on an automorphic scalar function can be computed with the periodized kernel. -/
theorem integralOperator_unfold (hD : IsFundamentalDomain G D μ)
    (k : X → X → ℂ) (f : X → ℂ) (hf : ∀ (g : G) y, f (g • y) = f y)
    (x : X) (hint : Integrable (fun y ↦ k x y * f y) μ) :
    integralOperator (μ.restrict D) (periodizedKernel (G := G) k) f x =
      integralOperator μ k f x := by
  have h := integral_periodization μ hD hint
  simpa only [integralOperator, periodizedKernel, hf, tsum_mul_right] using h

end SelbergZeta
