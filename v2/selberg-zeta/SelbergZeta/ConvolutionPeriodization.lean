import SelbergZeta.Unfolding
import SelbergZeta.WeakSymmetry
import SelbergZeta.GeometricTrace

/-!
Periodization respects convolution. Absolute integral bounds justify all infinite
sum/integral exchanges and imply integrability of the periodized integrand.
The adjoint kernel gives the geometric diagonal of a positive convolution.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SelbergZeta

theorem integrable_series_of_norm_integrals {I X : Type*} [Countable I]
    [MeasurableSpace X] (μ : Measure X) (f : I → X → ℂ)
    (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    Integrable (fun x ↦ ∑' i, f i x) μ := by
  classical
  have ha := ae_summable_norm_of_integral μ f hi hs
  refine ⟨aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
    (fun s ↦ s.aestronglyMeasurable_fun_sum (fun i _ ↦ (hi i).1)) ?_, ?_⟩
  · filter_upwards [ha] with x hx
    exact hx.of_norm.hasSum
  · calc
      (∫⁻ x, ‖∑' i, f i x‖ₑ ∂μ) ≤ ∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ :=
        lintegral_mono (fun _ ↦ enorm_tsum_le_tsum_enorm)
      _ = ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ := lintegral_tsum (fun i ↦ (hi i).1.enorm)
      _ < ∞ := by
        simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
        exact hs.tsum_ofReal_lt_top

variable {G X : Type*} [Group G] [MulAction G X]

def kernelAdjoint (k : X → X → ℂ) (x y : X) : ℂ := star (k y x)

theorem kernelAdjoint_invariant {k : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) :
    IsPointPairInvariant (G := G) (kernelAdjoint k) := by
  intro g x y
  simp only [kernelAdjoint, hk g]

theorem periodizedKernel_adjoint {k : X → X → ℂ}
    (hk : IsPointPairInvariant (G := G) k) (x y : X) :
    periodizedKernel (G := G) (kernelAdjoint k) x y =
      star (periodizedKernel (G := G) k y x) := by
  have he (g : G) : k (g • y) x = k y (g⁻¹ • x) := by
    simpa only [smul_inv_smul] using hk g y (g⁻¹ • x)
  simp only [periodizedKernel, kernelAdjoint, he, tsum_star]
  exact (Equiv.inv G).tsum_eq (fun g ↦ star (k y (g • x)))

variable [MeasurableSpace X] [MeasurableConstSMul G X] [Countable G]
    (μ : Measure X) [SMulInvariantMeasure G X μ] {D : Set X}

/-- A convolution on the covering space descends to composition on the domain. -/
theorem periodizedKernel_convolution (hD : IsFundamentalDomain G D μ)
    (k l : X → X → ℂ) (hl : IsPointPairInvariant (G := G) l) (x z : X)
    (hi : ∀ g : G, Integrable (fun y ↦ k x y * l y (g • z)) μ)
    (hs : Summable fun g : G ↦ ∫ y, ‖k x y * l y (g • z)‖ ∂μ) :
    periodizedKernel (G := G) (kernelComp μ k l) x z =
      kernelComp (μ.restrict D) (periodizedKernel (G := G) k)
        (periodizedKernel (G := G) l) x z := by
  have hint : Integrable (fun y ↦ k x y * periodizedKernel (G := G) l y z) μ := by
    simpa only [periodizedKernel, tsum_mul_left] using
      integrable_series_of_norm_integrals μ (fun g y ↦ k x y * l y (g • z)) hi hs
  calc
    _ = ∫ y, ∑' g : G, k x y * l y (g • z) ∂μ :=
      integral_tsum_of_summable_integral_norm hi hs
    _ = integralOperator μ k (fun y ↦ periodizedKernel (G := G) l y z) x := by
      simp only [integralOperator, periodizedKernel, tsum_mul_left]
    _ = _ := (integralOperator_unfold μ hD k
      (fun y ↦ periodizedKernel (G := G) l y z)
      (fun g y ↦ periodizedKernel_left_invariant hl g y z) x hint).symm

/-- The positive convolution diagonal is the squared norm of a periodized row. -/
theorem periodized_positive_convolution_diagonal (hD : IsFundamentalDomain G D μ)
    (k : X → X → ℂ) (hk : IsPointPairInvariant (G := G) k) (x : X)
    (hi : ∀ g : G, Integrable (fun y ↦ k x y * star (k (g • x) y)) μ)
    (hs : Summable fun g : G ↦ ∫ y, ‖k x y * star (k (g • x) y)‖ ∂μ) :
    periodizedKernel (G := G) (kernelComp μ k (kernelAdjoint k)) x x =
      ∫ y in D, ((‖periodizedKernel (G := G) k x y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  rw [periodizedKernel_convolution μ hD k (kernelAdjoint k) (kernelAdjoint_invariant hk) x x hi hs]
  unfold kernelComp
  apply integral_congr_ae
  filter_upwards [] with y
  rw [periodizedKernel_adjoint hk]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (periodizedKernel (G := G) k x y)

end SelbergZeta
