import SelbergZeta.QuotientSourceUnfolding
import SelbergZeta.QuotientWeakLaplacian

/-! The local distributional PDE derived from the global variational
quotient Laplacian, on covering charts crossing arbitrary identified sides. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff SchwartzMap LineDeriv Laplacian InnerProductSpace

namespace SelbergZeta

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)
  (hDo : IsOpen D) (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
  [IsFiniteMeasure (volume.restrict D)]

include hDo hdisj in
/-- A weak global solution satisfies `Δu = -y⁻² f` locally. The right side
is an explicitly constructed L² function. No local PDE is assumed. -/
theorem quotientVariational_chart_PDE
    (u : quotientSobolev (G := Γ) D) (f : Lp ℂ 2 (orbitMeasure (G := Γ) volume D))
    (hu : ∀ v : quotientSobolev (G := Γ) D,
      quotientDirichletForm D u v = inner ℂ f (quotientSobolevInclusion (G := Γ) D v))
    {Ω : Set ℂ} (hΩK : Ω ⊆ UpperHalfPlane.coe '' K)
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχ : ∀ w ∈ Ω, χ w = 1) :
    locallyEqualTempered Ω (Δ (quotientChartEuclideanValue Γ hD hDc hK u : 𝓢'(ℂ, ℂ)))
      ((-schwartzCutoffL2 (inverseSquaredHeightCutoff χ hc hs)
        (quotientL2EuclideanChart Γ hD hDc hK f) : Lp ℂ 2 (volume : Measure ℂ)) : 𝓢'(ℂ, ℂ)) := by
  intro φ hφc hφs
  have hφK := hφs.trans hΩK
  have hφH : tsupport φ ⊆ {w : ℂ | 0 < w.im} := by
    rintro w hw
    obtain ⟨z, _, rfl⟩ := hφK hw
    exact z.im_pos
  let v := quotientDistributionTest Γ hDc φ hφc hφH
  have hv := congrArg (starRingEnd ℂ) (hu v)
  simp only [quotientDirichletForm, inner_conj_symm] at hv
  have hg := quotientDistributionTest_green Γ hD hDc hK φ hφc hφH hφK u
  have hr := quotientDistributionTest_inner Γ hD hDc hK hDo hdisj φ hφc hφH hφK f
  have he : (quotientChartEuclideanValue Γ hD hDc hK u : 𝓢'(ℂ, ℂ)) (Δ φ) =
      -(quotientL2EuclideanChart Γ hD hDc hK f : 𝓢'(ℂ, ℂ))
        (inverseSquaredHeightCutoff φ hφc hφH) := by
    change quotientDirichletForm D v u = _ at hv
    change quotientDirichletForm D v u = _ at hg
    have h := hg.symm.trans (hv.trans hr)
    exact neg_eq_iff_eq_neg.mp h
  rw [TemperedDistribution.laplacian_apply_apply, he]
  have ht : SchwartzMap.smulLeftCLM ℂ (inverseSquaredHeightCutoff χ hc hs) φ =
      inverseSquaredHeightCutoff φ hφc hφH := by
    ext w
    simp only [SchwartzMap.smulLeftCLM_apply_apply (inverseSquaredHeightCutoff χ hc hs).hasTemperateGrowth,
      inverseSquaredHeightCutoff_apply, smul_eq_mul]
    by_cases hw : w ∈ tsupport φ
    · rw [hχ w (hφs hw), one_mul, mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero, zero_mul]
  change _ = (Lp.toTemperedDistributionCLM ℂ volume 2
    (-schwartzCutoffL2 (inverseSquaredHeightCutoff χ hc hs)
      (quotientL2EuclideanChart Γ hD hDc hK f))) φ
  rw [map_neg]
  change _ = -((schwartzCutoffL2 _ _ : Lp ℂ 2 (volume : Measure ℂ)) : 𝓢'(ℂ, ℂ)) φ
  rw [schwartzCutoffL2_tempered]
  change _ = -(quotientL2EuclideanChart Γ hD hDc hK f : 𝓢'(ℂ, ℂ))
    (SchwartzMap.smulLeftCLM ℂ (inverseSquaredHeightCutoff χ hc hs) φ)
  rw [ht]

/-- The graph of the constructed quotient Laplacian satisfies the geometric
coordinate PDE; it is no longer an additional hypothesis on that operator. -/
theorem quotientWeakLaplacian_chart_PDE
    (x f : Lp ℂ 2 (orbitMeasure (G := Γ) volume D))
    (hx : ∃ hx : x ∈ (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj).domain,
      quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj ⟨x, hx⟩ = f)
    {Ω : Set ℂ} (hΩK : Ω ⊆ UpperHalfPlane.coe '' K)
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχ : ∀ w ∈ Ω, χ w = 1) :
    locallyEqualTempered Ω (Δ (quotientL2EuclideanChart Γ hD hDc hK x : 𝓢'(ℂ, ℂ)))
      ((-schwartzCutoffL2 (inverseSquaredHeightCutoff χ hc hs)
        (quotientL2EuclideanChart Γ hD hDc hK f) : Lp ℂ 2 (volume : Measure ℂ)) : 𝓢'(ℂ, ℂ)) := by
  obtain ⟨u, hu, hw⟩ := (quotientWeakLaplacian_graph_iff (subgroup_action_contDiff Γ) hDo hdisj x f).mp hx
  rw [← hu, quotientL2EuclideanChart_on_sobolev]
  exact quotientVariational_chart_PDE Γ hD hDc hK hDo hdisj u f hw hΩK χ hc hs hχ

end SelbergZeta
