import SelbergZeta.AutomorphicL2
import SelbergZeta.KernelTrace

/-!
The descended periodized kernel now acts on the constructed quotient L² space.
Square-integrability of its conjugate rows and of the row family are explicit
analytic hypotheses. Boundedness and compactness are derived, and pullback of
the operator is the expected integral over the fundamental domain.
Geometric estimates establishing these hypotheses for Selberg's kernels remain open.
Periodization uses a totalized tsum; convergence of that series is a separate
obligation, not a consequence of square-integrability of its totalized value.
-/

noncomputable section

open MeasureTheory

namespace SelbergZeta

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (k : X → X → ℂ) (hk : IsPointPairInvariant (G := G) k)

def quotientKernelRows
    (hr : ∀ q, MemLp (fun r ↦ star (quotientPeriodizedKernel k hk q r)) 2
      (orbitMeasure (G := G) μ D)) :
    Quotient (MulAction.orbitRel G X) → Lp ℂ 2 (orbitMeasure (G := G) μ D) :=
  fun q ↦ (hr q).toLp (fun r ↦ star (quotientPeriodizedKernel k hk q r))

variable (hr : ∀ q, MemLp (fun r ↦ star (quotientPeriodizedKernel k hk q r)) 2
      (orbitMeasure (G := G) μ D))
    (hK : MemLp (quotientKernelRows μ D k hk hr) 2 (orbitMeasure (G := G) μ D))

def automorphicKernel :
    Lp ℂ 2 (orbitMeasure (G := G) μ D) →L[ℂ] Lp ℂ 2 (orbitMeasure (G := G) μ D) :=
  kernelAnalysis (hK.toLp (quotientKernelRows μ D k hk hr))

theorem automorphicKernel_compact : IsCompactOperator (automorphicKernel μ D k hk hr hK) :=
  kernelAnalysis_compact _

/-- The conjugation in the L² pairing gives the original, unconjugated kernel. -/
theorem automorphicKernel_apply_ae (f : Lp ℂ 2 (orbitMeasure (G := G) μ D)) :
    automorphicKernel μ D k hk hr hK f =ᵐ[orbitMeasure (G := G) μ D]
      fun q ↦ ∫ r, quotientPeriodizedKernel k hk q r * f r ∂orbitMeasure (G := G) μ D := by
  filter_upwards [kernelAnalysis_apply_integral (hK.toLp _) f,
    hK.coeFn_toLp] with q hq hrow
  change (kernelAnalysis (hK.toLp _) f) q = _
  rw [hq, hrow]
  apply integral_congr_ae
  filter_upwards [(hr q).coeFn_toLp] with r hqr
  change star ((hr q).toLp _ r) * f r = _
  rw [hqr, star_star]

/-- Pulling back the constructed quotient operator gives the periodized integral on D. -/
theorem automorphicKernel_domain_integral (f : Lp ℂ 2 (orbitMeasure (G := G) μ D)) :
    automorphicPullback μ D (automorphicKernel μ D k hk hr hK f) =ᵐ[μ.restrict D]
      fun x ↦ ∫ y in D, periodizedKernel (G := G) k x y *
        f (Quotient.mk (MulAction.orbitRel G X) y) ∂μ := by
  have hm : Measurable (Quotient.mk (MulAction.orbitRel G X)) := measurable_quotient_mk''
  have hA := ae_of_ae_map hm.aemeasurable (automorphicKernel_apply_ae μ D k hk hr hK f)
  filter_upwards [automorphicPullback_apply_ae μ D (automorphicKernel μ D k hk hr hK f),
    hA] with x hx hq
  rw [hx, hq]
  have hi : AEStronglyMeasurable (fun r ↦
      quotientPeriodizedKernel k hk (Quotient.mk _ x) r * f r)
      (orbitMeasure (G := G) μ D) := by
    have hmrow := (hr (Quotient.mk _ x)).1.star.mul (Lp.memLp f).1
    change AEStronglyMeasurable (fun r ↦
      star (star (quotientPeriodizedKernel k hk (Quotient.mk _ x) r)) * f r)
      (orbitMeasure (G := G) μ D) at hmrow
    simpa only [star_star] using hmrow
  exact integral_map hm.aemeasurable hi

end SelbergZeta
