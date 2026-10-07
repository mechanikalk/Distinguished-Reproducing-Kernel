import SelbergZeta.QuotientLocalizedRellich
import SelbergZeta.LocalWeakEllipticRegularity
import SelbergZeta.TemperedChartLocality

/-!
Local regularity is independent of the compact covering chart used to
represent a quotient Sobolev function. The chart restrictions and their
first derivatives are the constructed maps, not supplied regularity data.

The local second-derivative theorem assumes a local distributional Laplace
equation. `QuotientLocalPDE.lean` derives that equation from the global
variational quotient Laplacian, and `QuotientOperatorRegularity.lean` gives
the resulting operator-domain regularity.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set UpperHalfPlane
open scoped SchwartzMap ContDiff LineDeriv Laplacian

namespace SelbergZeta

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D K L : Set ℍ} (hD : IsFundamentalDomain Γ D volume)
  (hDc : IsCompact (closure D)) (hK : IsCompact K) (hL : IsCompact L)

/-- The localized function does not depend on which compact chart contains
the cutoff. This holds on the completed energy space. -/
theorem quotientLocalizedValue_chart_independent (χ : 𝓢(ℂ, ℂ))
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im})
    (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (hχL : tsupport χ ⊆ UpperHalfPlane.coe '' L)
    (u : quotientSobolev (G := Γ) D) :
    quotientLocalizedValue Γ hD hDc hK χ u =
      quotientLocalizedValue Γ hD hDc hL χ u := by
  refine (quotientSmoothCoreInclusion_denseRange (G := Γ) D).induction_on u ?_ ?_
  · exact isClosed_eq (quotientLocalizedValue Γ hD hDc hK χ).continuous
      (quotientLocalizedValue Γ hD hDc hL χ).continuous
  · intro q
    rw [quotientLocalizedValue_core Γ hD hDc hK χ hc hs hχK q,
      quotientLocalizedValue_core Γ hD hDc hL χ hc hs hχL q]

/-- The local equation transfers to a second representation of the same
quotient function, including overlapping charts crossing domain sides. -/
theorem quotientLocalizedLaplacian_chart_independent (χ : 𝓢(ℂ, ℂ))
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im})
    (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (hχL : tsupport χ ⊆ UpperHalfPlane.coe '' L)
    (u : quotientSobolev (G := Γ) D) (Ω : Set ℂ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    locallyEqualTempered Ω
      (Δ (quotientLocalizedValue Γ hD hDc hK χ u : 𝓢'(ℂ, ℂ))) (f : 𝓢'(ℂ, ℂ)) ↔
    locallyEqualTempered Ω
      (Δ (quotientLocalizedValue Γ hD hDc hL χ u : 𝓢'(ℂ, ℂ))) (f : 𝓢'(ℂ, ℂ)) := by
  rw [quotientLocalizedValue_chart_independent Γ hD hDc hK hL χ hc hs hχK hχL u]

/-- Interior H² regularity for the actual localized quotient function.
All weak first derivatives are proved from the quotient energy completion;
the only PDE hypothesis is the displayed local Laplace equation. -/
theorem quotientLocalizedWeakLaplacian_secondDerivative_L2
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im}) (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (u : quotientSobolev (G := Γ) D) {Ω : Set ℂ} (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : locallyEqualTempered Ω
      (Δ (quotientLocalizedValue Γ hD hDc hK χ u : 𝓢'(ℂ, ℂ))) (f : 𝓢'(ℂ, ℂ)))
    (ψ : 𝓢(ℂ, ℂ)) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (e d : ℂ) :
    ∃ v : Lp ℂ 2 (volume : Measure ℂ),
      (v : 𝓢'(ℂ, ℂ)) = ∂_{d} (∂_{e}
        (schwartzCutoffL2 ψ (quotientLocalizedValue Γ hD hDc hK χ u) : 𝓢'(ℂ, ℂ))) := by
  apply localWeakLaplacian_secondDerivative_L2 Complex.orthonormalBasisOneI
    (quotientLocalizedValue Γ hD hDc hK χ u) f
    (fun i ↦ quotientLocalizedDerivative Γ hD hDc hK χ hc hs i u) _ hf ψ hψc hψs e d
  intro i
  have he : Complex.orthonormalBasisOneI i = quotientFrameAxis i := by
    fin_cases i <;> simp [Complex.coe_orthonormalBasisOneI, quotientFrameAxis]
  rw [he, quotientLocalizedValue_weakDerivative Γ hD hDc hK χ hc hs hχK u i]
  exact fun _ _ _ ↦ rfl

/-- A local equation verified using one covering chart supplies H² regularity
in any other chart containing the same localization. -/
theorem quotientWeakH2_transfer_chart
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im})
    (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (hχL : tsupport χ ⊆ UpperHalfPlane.coe '' L)
    (u : quotientSobolev (G := Γ) D) {Ω : Set ℂ} (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : locallyEqualTempered Ω
      (Δ (quotientLocalizedValue Γ hD hDc hK χ u : 𝓢'(ℂ, ℂ))) (f : 𝓢'(ℂ, ℂ)))
    (ψ : 𝓢(ℂ, ℂ)) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (e d : ℂ) :
    ∃ v : Lp ℂ 2 (volume : Measure ℂ),
      (v : 𝓢'(ℂ, ℂ)) = ∂_{d} (∂_{e}
        (schwartzCutoffL2 ψ (quotientLocalizedValue Γ hD hDc hL χ u) : 𝓢'(ℂ, ℂ))) := by
  apply quotientLocalizedWeakLaplacian_secondDerivative_L2 Γ hD hDc hL χ hc hs hχL
    u f _ ψ hψc hψs e d
  exact (quotientLocalizedLaplacian_chart_independent Γ hD hDc hK hL χ hc hs hχK hχL
    u Ω f).mp hf

/-- A local PDE for the unlocalized chart value implies interior H²
regularity in a second covering chart. The auxiliary cutoff is one throughout
the region of the equation, so the conclusion concerns the original value. -/
theorem quotientChartWeakLaplacian_secondDerivative_L2
    (χ : 𝓢(ℂ, ℂ)) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {w : ℂ | 0 < w.im})
    (hχK : tsupport χ ⊆ UpperHalfPlane.coe '' K)
    (hχL : tsupport χ ⊆ UpperHalfPlane.coe '' L)
    (u : quotientSobolev (G := Γ) D) {Ω : Set ℂ}
    (hχΩ : ∀ w ∈ Ω, χ w = 1) (f : Lp ℂ 2 (volume : Measure ℂ))
    (hf : locallyEqualTempered Ω
      (Δ (quotientChartEuclideanValue Γ hD hDc hK u : 𝓢'(ℂ, ℂ))) (f : 𝓢'(ℂ, ℂ)))
    (ψ : 𝓢(ℂ, ℂ)) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (e d : ℂ) :
    ∃ v : Lp ℂ 2 (volume : Measure ℂ),
      (v : 𝓢'(ℂ, ℂ)) = ∂_{d} (∂_{e}
        (schwartzCutoffL2 ψ (quotientChartEuclideanValue Γ hD hDc hL u) : 𝓢'(ℂ, ℂ))) := by
  have hf' : locallyEqualTempered Ω
      (Δ (quotientLocalizedValue Γ hD hDc hK χ u : 𝓢'(ℂ, ℂ))) (f : 𝓢'(ℂ, ℂ)) := by
    change locallyEqualTempered Ω
      (Δ (schwartzCutoffL2 χ (quotientChartEuclideanValue Γ hD hDc hK u) : 𝓢'(ℂ, ℂ))) _
    rw [schwartzCutoffL2_tempered]
    exact locallyEqualTempered_trans
      (locallyEqualTempered_laplacian Complex.orthonormalBasisOneI
        (tempered_cutoff_local_eq χ hχΩ _)) hf
  obtain ⟨v, hv⟩ := quotientWeakH2_transfer_chart Γ hD hDc hK hL χ hc hs hχK hχL
    u f hf' ψ hψc hψs e d
  have he : schwartzCutoffL2 ψ (quotientLocalizedValue Γ hD hDc hL χ u) =
      schwartzCutoffL2 ψ (quotientChartEuclideanValue Γ hD hDc hL u) :=
    schwartzCutoffL2_inner_one ψ χ (fun w hw ↦ hχΩ w (hψs hw)) _
  exact ⟨v, by simpa only [he] using hv⟩

end SelbergZeta
