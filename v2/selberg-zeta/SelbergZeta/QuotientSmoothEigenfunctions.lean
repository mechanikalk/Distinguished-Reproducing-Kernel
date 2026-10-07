import SelbergZeta.QuotientEigenfunctionRegularity
import SelbergZeta.WeakSobolevSmoothRepresentative
import SelbergZeta.QuotientCompactCutoff

/-! Smooth representatives of actual quotient eigenfunctions. Compact
localizations are reconstructed by inverse Fourier integration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap ContDiff Topology Manifold

namespace SelbergZeta

theorem compactSchwartzCutoff_one_near {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {z : ℂ} (hz : z ∈ Ω) :
    ∃ χ : 𝓢(ℂ, ℂ), HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ᶠ w in 𝓝 z, χ w = 1 := by
  obtain ⟨K, hK, hzK, hKΩ⟩ := exists_compact_between (isCompact_singleton (x := z))
    hΩ (singleton_subset_iff.mpr hz)
  obtain ⟨f, hf1, hf0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℂ)) (n := ⊤) isClosed_singleton hzK
  have hfc : HasCompactSupport (fun w ↦ (f w : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro w hw
    by_contra hn
    exact hw (by simp only [hf0 w hn, Complex.ofReal_zero])
  let χ := hfc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contMDiff.contDiff)
  refine ⟨χ, hfc, ?_, ?_⟩
  · apply Subset.trans (b := K) ?_ hKΩ
    exact closure_minimal (fun w hw ↦ by
      by_contra hn
      change (f w : ℂ) ≠ 0 at hw
      exact hw (by simp only [hf0 w hn, Complex.ofReal_zero])) hK.isClosed
  · have hf : ∀ᶠ w in 𝓝 z, f w = 1 := by simpa only [nhdsSet_singleton] using hf1
    filter_upwards [hf] with w hw
    change (f w : ℂ) = 1
    rw [hw, Complex.ofReal_one]

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K)
  (hDo : IsOpen D) (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
  [IsFiniteMeasure (volume.restrict D)]

omit [IsFiniteMeasure (volume.restrict D)] in
/-- The coordinate realization agrees with the raw automorphic lift on its
compact chart; its zero extension is made explicit. -/
theorem quotientL2EuclideanChart_ae
    (x : Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) :
    quotientL2EuclideanChart Γ hD hDc hK x =ᵐ[volume]
      (UpperHalfPlane.coe '' K).indicator (quotientLiftCoordinates (G := Γ) x) :=
  hyperbolicChartToEuclidean_of_ae hK _ _ (quotientCompactLift_ae hD hDc hK x)

/-- Every compact localization of a weak eigenvector has a smooth
representative, with no local PDE or regularity supplied as a hypothesis. -/
theorem quotientWeakEigenfunction_smooth_localization
    (x : Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) (ev : ℂ)
    (hx : ∃ hx : x ∈ (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj).domain,
      quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj ⟨x, hx⟩ = ev • x)
    (ψ : 𝓢(ℂ, ℂ)) (hψc : HasCompactSupport ψ) (hψK : tsupport ψ ⊆ UpperHalfPlane.coe '' K) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧
      schwartzCutoffL2 ψ (quotientL2EuclideanChart Γ hD hDc hK x) =ᵐ[volume] F := by
  obtain ⟨χ, hc, hs, hχ⟩ := upperHalfPlane_compact_cutoff (D := K)
    (by simpa only [hK.isClosed.closure_eq] using hK)
  apply weakSobolev_all_smooth_representative
  intro n
  rw [schwartzCutoffL2_tempered]
  apply quotientWeakEigenfunction_local_all_orders Γ hD hDc hK hDo hdisj x ev hx
    (Ω := UpperHalfPlane.coe '' K) Subset.rfl χ hc hs ?_ n ψ hψc hψK
  rintro w ⟨z, hz, rfl⟩
  exact hχ z hz

include hD hDc in
/-- Around every point of the covering upper half-plane, the actual weak
eigenvector agrees almost everywhere with a smooth function. -/
theorem quotientWeakEigenfunction_local_smooth
    (x : Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) (ev : ℂ)
    (hx : ∃ hx : x ∈ (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj).domain,
      quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj ⟨x, hx⟩ = ev • x)
    (z : ℂ) (hz : 0 < z.im) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ {w : ℂ | 0 < w.im} ∧
      ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧
        quotientLiftCoordinates (G := Γ) x =ᵐ[volume.restrict U] F := by
  obtain ⟨ψ, hc, hs, hψ⟩ := compactSchwartzCutoff_one_near isOpen_upperHalfPlaneSet hz
  obtain ⟨L, hL, hψL⟩ := upperHalfPlane_cutoff_chart ψ hc hs
  obtain ⟨F, hF, he⟩ := quotientWeakEigenfunction_smooth_localization Γ hD hDc hL
    hDo hdisj x ev hx ψ hc hψL
  obtain ⟨U, hUz, hU, hzU⟩ := mem_nhds_iff.mp hψ
  have hUH : U ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    apply hs
    apply subset_tsupport
    change ψ w ≠ 0
    rw [hUz hw]
    exact one_ne_zero
  refine ⟨U, hU, hzU, hUH, F, hF, ?_⟩
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [he, schwartzCutoffL2_ae ψ (quotientL2EuclideanChart Γ hD hDc hL x),
    quotientL2EuclideanChart_ae Γ hD hDc hL x] with w h₁ h₂ h₃ hw
  have hwL : w ∈ UpperHalfPlane.coe '' L := by
    apply hψL
    apply subset_tsupport
    change ψ w ≠ 0
    rw [hUz hw]
    exact one_ne_zero
  rw [h₂, h₃, indicator_of_mem hwL, hUz hw, one_mul] at h₁
  exact h₁

end SelbergZeta
