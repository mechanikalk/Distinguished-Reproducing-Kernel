import SelbergZeta.RellichCutoff

/-! Local distributional equations are unchanged by a cutoff that is one
on the region being tested. This makes local PDEs usable before localization. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped SchwartzMap ContDiff LineDeriv Laplacian

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem locallyEqualTempered_trans {Ω : Set E} {T S U : 𝓢'(E, ℂ)}
    (h : locallyEqualTempered Ω T S) (h' : locallyEqualTempered Ω S U) :
    locallyEqualTempered Ω T U := fun φ hc hs ↦ (h φ hc hs).trans (h' φ hc hs)

theorem locallyEqualTempered_lineDeriv {Ω : Set E} {T S : 𝓢'(E, ℂ)}
    (h : locallyEqualTempered Ω T S) (e : E) :
    locallyEqualTempered Ω (∂_{e} T) (∂_{e} S) := by
  intro φ hc hs
  have hdc : HasCompactSupport ((∂_{e} φ : 𝓢(E, ℂ)) : E → ℂ) := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using hc.fderiv_apply ℝ e
  have hds : tsupport ((∂_{e} φ : 𝓢(E, ℂ)) : E → ℂ) ⊆ Ω := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (tsupport_fderiv_apply_subset (f := (φ : E → ℂ)) ℝ e).trans hs
  simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, h (∂_{e} φ) hdc hds]

theorem tempered_cutoff_local_eq {Ω : Set E} (χ : 𝓢(E, ℂ))
    (hχ : ∀ x ∈ Ω, χ x = 1) (T : 𝓢'(E, ℂ)) :
    locallyEqualTempered Ω (TemperedDistribution.smulLeftCLM ℂ χ T) T := by
  intro φ _ hs
  change T (SchwartzMap.smulLeftCLM ℂ χ φ) = T φ
  congr 1
  ext x
  simp only [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul]
  by_cases hx : x ∈ tsupport φ
  · rw [hχ x (hs hx), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

variable [FiniteDimensional ℝ E]

theorem locallyEqualTempered_laplacian {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {Ω : Set E} {T S : 𝓢'(E, ℂ)}
    (h : locallyEqualTempered Ω T S) : locallyEqualTempered Ω (Δ T) (Δ S) := by
  intro φ hc hs
  simp only [TemperedDistribution.laplacian_eq_sum b, UniformConvergenceCLM.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact locallyEqualTempered_lineDeriv (locallyEqualTempered_lineDeriv h (b i)) (b i) φ hc hs

variable [MeasurableSpace E] [BorelSpace E]

theorem schwartzCutoffL2_inner_one (ψ χ : 𝓢(E, ℂ))
    (hχ : ∀ x ∈ tsupport ψ, χ x = 1) (u : Lp ℂ 2 (volume : Measure E)) :
    schwartzCutoffL2 ψ (schwartzCutoffL2 χ u) = schwartzCutoffL2 ψ u := by
  apply Lp.ext
  filter_upwards [schwartzCutoffL2_ae ψ (schwartzCutoffL2 χ u), schwartzCutoffL2_ae χ u,
    schwartzCutoffL2_ae ψ u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases hx : x ∈ tsupport ψ
  · rw [hχ x hx, one_mul]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]

end SelbergZeta
