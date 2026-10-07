import SelbergZeta.TemperedLocalization

/-!
Interior H² regularity for weak H¹ solutions of the Euclidean Laplace
equation. Only compactly supported tests inside the domain enter the weak
equations. For every smooth cutoff supported there, the localized solution
has L² first and second weak derivatives, constructed by Fourier analysis.
The input functions can be zero extensions of functions on a bounded chart;
no global weak equation across the chart boundary is assumed.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set
open scoped SchwartzMap ContDiff LineDeriv Laplacian

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]

theorem localWeakLaplacian_cutoff_L2 (b : OrthonormalBasis ι ℝ E) {Ω : Set E}
    (u f : Lp ℂ 2 (volume : Measure E)) (g : ι → Lp ℂ 2 (volume : Measure E))
    (hg : ∀ i, locallyEqualTempered Ω (∂_{b i} (u : 𝓢'(E, ℂ))) (g i : 𝓢'(E, ℂ)))
    (hf : locallyEqualTempered Ω (Δ (u : 𝓢'(E, ℂ))) (f : 𝓢'(E, ℂ)))
    (χ : 𝓢(E, ℂ)) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∃ F : Lp ℂ 2 (volume : Measure E),
      Δ (schwartzCutoffL2 χ u : 𝓢'(E, ℂ)) = (F : 𝓢'(E, ℂ)) := by
  let F : Lp ℂ 2 (volume : Measure E) :=
    (∑ i, (schwartzCutoffL2 (∂_{b i} (∂_{b i} χ)) u +
      (2 : ℂ) • schwartzCutoffL2 (∂_{b i} χ) (g i))) + schwartzCutoffL2 χ f
  have hdc (i : ι) : HasCompactSupport ((∂_{b i} χ : 𝓢(E, ℂ)) : E → ℂ) := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using hc.fderiv_apply ℝ (b i)
  have hds (i : ι) : tsupport ((∂_{b i} χ : 𝓢(E, ℂ)) : E → ℂ) ⊆ Ω := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (tsupport_fderiv_apply_subset (f := (χ : E → ℂ)) ℝ (b i)).trans hs
  have hF : (F : 𝓢'(E, ℂ)) =
      (∑ i, (TemperedDistribution.smulLeftCLM ℂ (∂_{b i} (∂_{b i} χ) : 𝓢(E, ℂ)) (u : 𝓢'(E, ℂ)) +
        (2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ (∂_{b i} χ : 𝓢(E, ℂ)) (g i : 𝓢'(E, ℂ)))) +
      TemperedDistribution.smulLeftCLM ℂ χ (f : 𝓢'(E, ℂ)) := by
    change (Lp.toTemperedDistributionCLM ℂ volume 2) F = _
    dsimp only [F]
    simp only [map_add, map_sum, map_smul, Lp.toTemperedDistributionCLM_apply,
      schwartzCutoffL2_tempered]
  refine ⟨F, ?_⟩
  rw [schwartzCutoffL2_tempered, tempered_cutoff_laplacian b, hF,
    tempered_cutoff_of_local_eq hf χ hc hs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [tempered_cutoff_of_local_eq (hg i) (∂_{b i} χ) (hdc i) (hds i)]

/-- Interior weak H² regularity, in the standard cutoff formulation. -/
theorem localWeakLaplacian_secondDerivative_L2 (b : OrthonormalBasis ι ℝ E) {Ω : Set E}
    (u f : Lp ℂ 2 (volume : Measure E)) (g : ι → Lp ℂ 2 (volume : Measure E))
    (hg : ∀ i, locallyEqualTempered Ω (∂_{b i} (u : 𝓢'(E, ℂ))) (g i : 𝓢'(E, ℂ)))
    (hf : locallyEqualTempered Ω (Δ (u : 𝓢'(E, ℂ))) (f : 𝓢'(E, ℂ)))
    (χ : 𝓢(E, ℂ)) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (e d : E) :
    ∃ v : Lp ℂ 2 (volume : Measure E),
      (v : 𝓢'(E, ℂ)) = ∂_{d} (∂_{e} (schwartzCutoffL2 χ u : 𝓢'(E, ℂ))) := by
  obtain ⟨F, hF⟩ := localWeakLaplacian_cutoff_L2 b u f g hg hf χ hc hs
  exact weakLaplacian_secondDerivative_L2 (schwartzCutoffL2 χ u) F hF e d

theorem localWeakLaplacian_firstDerivative_L2 (b : OrthonormalBasis ι ℝ E) {Ω : Set E}
    (u f : Lp ℂ 2 (volume : Measure E)) (g : ι → Lp ℂ 2 (volume : Measure E))
    (hg : ∀ i, locallyEqualTempered Ω (∂_{b i} (u : 𝓢'(E, ℂ))) (g i : 𝓢'(E, ℂ)))
    (hf : locallyEqualTempered Ω (Δ (u : 𝓢'(E, ℂ))) (f : 𝓢'(E, ℂ)))
    (χ : 𝓢(E, ℂ)) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (e : E) :
    ∃ v : Lp ℂ 2 (volume : Measure E),
      (v : 𝓢'(E, ℂ)) = ∂_{e} (schwartzCutoffL2 χ u : 𝓢'(E, ℂ)) := by
  obtain ⟨F, hF⟩ := localWeakLaplacian_cutoff_L2 b u f g hg hf χ hc hs
  exact weakLaplacian_firstDerivative_L2 (schwartzCutoffL2 χ u) F hF e

end SelbergZeta
