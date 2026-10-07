import SelbergZeta.ConvolutionTrace

/-!
The absolute overlap bounds used for the convolution trace imply integrability
of the periodized kernel's row energy. In particular, once its quotient rows
are defined and measurable, their L² bound is a conclusion rather than a
separate hypothesis. Geometric construction of admissible kernels is separate.
-/

noncomputable section

open MeasureTheory

namespace SelbergZeta

variable {G X : Type*} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
    [MeasurableConstSMul G X] (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    (D : Set X) (k : X → X → ℂ)
    (hi : ∀ g : G, Integrable (fun p : X × X ↦ k p.1 p.2 * star (k (g • p.1) p.2))
      ((μ.restrict D).prod μ))
    (hs : Summable fun g : G ↦ ∫ x in D, ∫ y,
      ‖k x y * star (k (g • x) y)‖ ∂μ ∂μ)
    (hD : IsFundamentalDomain G D μ) (hk : IsPointPairInvariant (G := G) k)

include hi hs hD hk

/-- Absolute convolution bounds control the actual periodized row energy. -/
theorem positive_convolution_energy_integrable :
    IntegrableOn (fun x ↦ ∫ y in D, ‖periodizedKernel (G := G) k x y‖ ^ 2 ∂μ) D μ := by
  have hq := integrable_series_of_norm_integrals (μ.restrict D)
    (fun g x ↦ kernelComp μ k (kernelAdjoint k) x (g • x))
    (positive_convolution_integrable_diagonal μ D k hi)
    (positive_convolution_summable_diagonal μ D k hi hs)
  have ha := ae_summable_section_integrals (μ.restrict D) μ
    (fun (g : G) (p : X × X) ↦ k p.1 p.2 * star (k (g • p.1) p.2)) hi hs
  apply hq.re.congr
  filter_upwards [ha] with x hx
  change (periodizedKernel (G := G) (kernelComp μ k (kernelAdjoint k)) x x).re = _
  rw [periodized_positive_convolution_diagonal μ hD k hk x hx.1 hx.2,
    integral_complex_ofReal, Complex.ofReal_re]

/-- Strong measurability of the L²-valued rows and the absolute overlap bound
give their global L² integrability on the quotient. -/
theorem quotientKernelRows_memLp_of_overlap
    (hr : ∀ q, MemLp (fun r ↦ star (quotientPeriodizedKernel k hk q r)) 2
      (orbitMeasure (G := G) μ D))
    (hm : AEStronglyMeasurable (quotientKernelRows μ D k hk hr)
      (orbitMeasure (G := G) μ D)) :
    MemLp (quotientKernelRows μ D k hk hr) 2 (orbitMeasure (G := G) μ D) := by
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((quotient_projection_measurePreserving (G := G) μ D).integrable_comp
    (hm.norm.pow 2)).mp
  change Integrable (fun x ↦ ‖quotientKernelRows μ D k hk hr (Quotient.mk _ x)‖ ^ 2)
    (μ.restrict D)
  simpa only [quotientKernelRows_norm_sq] using
    positive_convolution_energy_integrable μ D k hi hs hD hk

end SelbergZeta
