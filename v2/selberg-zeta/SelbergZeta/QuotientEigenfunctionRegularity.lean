import SelbergZeta.QuotientLocalPDE
import SelbergZeta.LocalEigenfunctionBootstrap

/-! Every weak quotient eigenfunction has every finite local Sobolev order.
The local equation and first weak derivatives are derived from the actual
variational quotient construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap LineDeriv Laplacian InnerProductSpace

namespace SelbergZeta

theorem weakSobolev_one_complex (T : 𝓢'(ℂ, ℂ)) (hT : HasL2Representative T)
    (hx : HasL2Representative (∂_{(1 : ℂ)} T))
    (hy : HasL2Representative (∂_{Complex.I} T)) : WeakSobolev 1 T := by
  obtain ⟨gx, hx⟩ := hx
  obtain ⟨gy, hy⟩ := hy
  refine ⟨hT, fun e ↦ ⟨(e.re : ℂ) • gx + (e.im : ℂ) • gy, ?_⟩⟩
  have he : e = e.re • (1 : ℂ) + e.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  change (Lp.toTemperedDistributionCLM ℂ volume 2) _ = _
  rw [map_add, map_smul, map_smul, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistributionCLM_apply, hx, hy]
  conv_rhs => rw [he, LineDeriv.lineDerivOp_left_add, LineDeriv.lineDerivOp_left_smul,
    LineDeriv.lineDerivOp_left_smul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)

theorem quotientChart_local_weakH1 (u : quotientSobolev (G := Γ) D)
    {Ω : Set ℂ} (hΩK : Ω ⊆ UpperHalfPlane.coe '' K) :
    LocalWeakSobolev Ω 1 (quotientChartEuclideanValue Γ hD hDc hK u : 𝓢'(ℂ, ℂ)) := by
  intro φ hc hs
  have hφK := hs.trans hΩK
  have hφH : tsupport φ ⊆ {w : ℂ | 0 < w.im} := by
    rintro w hw
    obtain ⟨z, _, rfl⟩ := hφK hw
    exact z.im_pos
  rw [← schwartzCutoffL2_tempered]
  apply weakSobolev_one_complex
  · exact ⟨_, rfl⟩
  · refine ⟨quotientLocalizedDerivative Γ hD hDc hK φ hc hφH 0 u, ?_⟩
    exact (quotientLocalizedValue_weakDerivative Γ hD hDc hK φ hc hφH hφK u 0).symm
  · refine ⟨quotientLocalizedDerivative Γ hD hDc hK φ hc hφH 1 u, ?_⟩
    exact (quotientLocalizedValue_weakDerivative Γ hD hDc hK φ hc hφH hφK u 1).symm

/-- Smooth multiplication of an L² representative agrees with multiplication
of its distribution, including an arbitrary complex scalar. -/
theorem neg_cutoff_smul_tempered (a : 𝓢(ℂ, ℂ)) (c : ℂ)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    ((-schwartzCutoffL2 a (c • u) : Lp ℂ 2 (volume : Measure ℂ)) : 𝓢'(ℂ, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ ((-c) • a : 𝓢(ℂ, ℂ)) (u : 𝓢'(ℂ, ℂ)) := by
  have hl : -schwartzCutoffL2 a (c • u) = (-c) • schwartzCutoffL2 a u := by
    change -(schwartzCutoffL2CLM a (c • u)) = (-c) • (schwartzCutoffL2CLM a u)
    rw [map_smul]
    exact (neg_smul c ((schwartzCutoffL2CLM a) u)).symm
  rw [hl]
  change (Lp.toTemperedDistributionCLM ℂ volume 2) ((-c) • schwartzCutoffL2 a u) = _
  rw [map_smul]
  change (-c) • (schwartzCutoffL2 a u : 𝓢'(ℂ, ℂ)) = _
  rw [schwartzCutoffL2_tempered]
  have he := TemperedDistribution.smulLeftCLM_smul (F := ℂ)
    (g := (a : ℂ → ℂ)) a.hasTemperateGrowth (-c)
  exact (congrArg (fun A ↦ A (u : 𝓢'(ℂ, ℂ))) he).symm

/-- All finite Sobolev orders for an eigenvector in the actual operator
domain. The local PDE is proved above, not required as input here. -/
theorem quotientWeakEigenfunction_local_all_orders
    (hDo : IsOpen D) (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    [IsFiniteMeasure (volume.restrict D)]
    (x : Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) (ev : ℂ)
    (hx : ∃ hx : x ∈ (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj).domain,
      quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj ⟨x, hx⟩ = ev • x)
    {Ω : Set ℂ} (hΩK : Ω ⊆ UpperHalfPlane.coe '' K)
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχ : ∀ w ∈ Ω, χ w = 1) :
    ∀ n : ℕ, LocalWeakSobolev Ω n (quotientL2EuclideanChart Γ hD hDc hK x : 𝓢'(ℂ, ℂ)) := by
  obtain ⟨u, hu, hw⟩ := (quotientWeakLaplacian_graph_iff (subgroup_action_contDiff Γ) hDo hdisj x (ev • x)).mp hx
  have hp := quotientWeakLaplacian_chart_PDE Γ hD hDc hK hDo hdisj x (ev • x) hx hΩK χ hc hs hχ
  rw [map_smul, neg_cutoff_smul_tempered] at hp
  apply localWeakSobolev_eigen_all _ ((-ev) • inverseSquaredHeightCutoff χ hc hs) hp
  rw [← hu, quotientL2EuclideanChart_on_sobolev]
  exact quotientChart_local_weakH1 Γ hD hDc hK u hΩK

end SelbergZeta
