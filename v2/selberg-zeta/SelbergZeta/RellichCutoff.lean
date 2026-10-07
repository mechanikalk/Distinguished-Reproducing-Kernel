import SelbergZeta.RellichWeakH1

/-! A compactly supported smooth spatial cutoff supplies the support condition
in the weak H¹ Rellich theorem. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped SchwartzMap ContDiff LineDeriv

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_schwartz_eq_one_on_compact {K : Set E} (hK : IsCompact K) :
    ∃ ψ : 𝓢(E, ℂ), ∀ x ∈ K, ψ x = 1 := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let b : ContDiffBump (0 : E) :=
    { rIn := max C 0 + 1
      rOut := max C 0 + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hc : HasCompactSupport (fun x : E ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), fun x hx ↦ ?_⟩
  change (b x : ℂ) = 1
  have hb : b x = 1 := b.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ max C 0 + 1
    have hxC : ‖x‖ ≤ C := hC x hx
    linarith [le_max_left C 0])
  simp only [hb, Complex.ofReal_one]

theorem schwartzCutoffL2_absorb (χ ψ : 𝓢(E, ℂ))
    (hψ : ∀ x ∈ tsupport χ, ψ x = 1) (u : Lp ℂ 2 (volume : Measure E)) :
    schwartzCutoffL2 ψ (schwartzCutoffL2 χ u) = schwartzCutoffL2 χ u := by
  apply Lp.ext
  filter_upwards [schwartzCutoffL2_ae ψ (schwartzCutoffL2 χ u), schwartzCutoffL2_ae χ u]
    with x h₁ h₂
  rw [h₁, h₂]
  by_cases hx : x ∈ tsupport χ
  · rw [hψ x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]

theorem cutoff_weakH1_compact {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (b : OrthonormalBasis ι ℝ E) (j : V →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (g : ι → V →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (χ : 𝓢(E, ℂ)) (hc : HasCompactSupport χ)
    (hg : ∀ v i, ∂_{b i} (schwartzCutoffL2 χ (j v) : 𝓢'(E, ℂ)) = (g i v : 𝓢'(E, ℂ))) :
    IsCompactOperator ((schwartzCutoffL2CLM χ).comp j) := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_eq_one_on_compact hc
  exact localized_weakH1_compact b _ g ψ (fun v ↦ schwartzCutoffL2_absorb χ ψ hψ (j v)) hg

end SelbergZeta
