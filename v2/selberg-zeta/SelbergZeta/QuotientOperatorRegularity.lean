import SelbergZeta.QuotientEigenfunctionRegularity

/-! Local H² regularity for every vector in the actual quotient operator
domain. The distributional equation is derived from its variational graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap LineDeriv Laplacian InnerProductSpace

namespace SelbergZeta

/-- The localized commutator gives one further order from a local Poisson
equation with a right-hand side of the preceding order. -/
theorem localWeakSobolev_poisson_step (n : ℕ) {Ω : Set ℂ} (T S : 𝓢'(ℂ, ℂ))
    (hf : locallyEqualTempered Ω (Δ T) S)
    (hT : LocalWeakSobolev Ω (n + 1) T) (hS : LocalWeakSobolev Ω n S) :
    LocalWeakSobolev Ω (n + 2) T := by
  intro χ hc hs
  have hd (e : ℂ) := hT (∂_{e} χ) (schwartz_derivative_hasCompactSupport χ hc e)
    ((schwartz_lineDeriv_tsupport_subset χ e).trans hs)
  have hdd (e : ℂ) := hT (∂_{e} (∂_{e} χ))
    (schwartz_derivative_hasCompactSupport _ (schwartz_derivative_hasCompactSupport χ hc e) e)
    (((schwartz_lineDeriv_tsupport_subset _ _).trans (schwartz_lineDeriv_tsupport_subset _ _)).trans hs)
  apply weakSobolev_laplacian_gain n _ (hT χ hc hs).l2
  rw [tempered_cutoff_laplacian_commutator, tempered_cutoff_of_local_eq hf χ hc hs]
  exact ((((hd 1).2 1).add ((hd Complex.I).2 Complex.I)).smul (2 : ℂ)).add
    (((hdd 1).1.add (hdd Complex.I).1).smul (-1 : ℂ)) |>.add (hS χ hc hs)

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)
  (hDo : IsOpen D) (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
  [IsFiniteMeasure (volume.restrict D)]

include hDo hdisj in
/-- Local H² for actual variational weak solutions with L² forcing. -/
theorem quotientVariational_chart_weakH2
    (u : quotientSobolev (G := Γ) D) (f : Lp ℂ 2 (orbitMeasure (G := Γ) volume D))
    (hu : ∀ v : quotientSobolev (G := Γ) D,
      quotientDirichletForm D u v = inner ℂ f (quotientSobolevInclusion (G := Γ) D v))
    {Ω : Set ℂ} (hΩK : Ω ⊆ UpperHalfPlane.coe '' K)
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχ : ∀ w ∈ Ω, χ w = 1) :
    LocalWeakSobolev Ω 2 (quotientChartEuclideanValue Γ hD hDc hK u : 𝓢'(ℂ, ℂ)) := by
  apply localWeakSobolev_poisson_step 0 _ _
    (quotientVariational_chart_PDE Γ hD hDc hK hDo hdisj u f hu hΩK χ hc hs hχ)
    (quotientChart_local_weakH1 Γ hD hDc hK u hΩK)
  intro ψ _ _
  exact ⟨schwartzCutoffL2 ψ _, schwartzCutoffL2_tempered ψ _⟩

/-- Local H² for the graph of the constructed self-adjoint operator. -/
theorem quotientWeakLaplacian_chart_weakH2
    (x f : Lp ℂ 2 (orbitMeasure (G := Γ) volume D))
    (hx : ∃ hx : x ∈ (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj).domain,
      quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj ⟨x, hx⟩ = f)
    {Ω : Set ℂ} (hΩK : Ω ⊆ UpperHalfPlane.coe '' K)
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχ : ∀ w ∈ Ω, χ w = 1) :
    LocalWeakSobolev Ω 2 (quotientL2EuclideanChart Γ hD hDc hK x : 𝓢'(ℂ, ℂ)) := by
  obtain ⟨u, hu, hw⟩ := (quotientWeakLaplacian_graph_iff (subgroup_action_contDiff Γ) hDo hdisj x f).mp hx
  rw [← hu, quotientL2EuclideanChart_on_sobolev]
  exact quotientVariational_chart_weakH2 Γ hD hDc hK hDo hdisj u f hw hΩK χ hc hs hχ

end SelbergZeta
