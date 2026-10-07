import SelbergZeta.QuotientEigenfunctionRepresentative
import SelbergZeta.QuotientCompactSpectrum

/-! The constructed compact quotient operator has a Hilbert eigenbasis whose
vectors have smooth automorphic representatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff

namespace SelbergZeta

/-- A complete eigenbasis with smooth quotient representatives, nonnegative
eigenvalues, operator-domain membership, and finite spectral sublevels. -/
theorem quotientWeakLaplacian_smooth_eigenbasis
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
    {D : Set ℍ} (hD : IsFundamentalDomain Γ D volume) (hDc : IsCompact (closure D))
    (hDo : IsOpen D) (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    [IsFiniteMeasure (volume.restrict D)] :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Lp ℂ 2 (orbitMeasure (G := Γ) volume D)))
      (ev : ι → ℝ) (q : ι → Quotient (MulAction.orbitRel Γ ℍ) → ℂ),
      (∀ i, 0 ≤ ev i) ∧
      (∀ i, ∃ hi : b i ∈ (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj).domain,
        quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj ⟨b i, hi⟩ = (ev i : ℂ) • b i) ∧
      (∀ M : ℝ, {i | ev i ≤ M}.Finite) ∧
      (∀ i, ContDiffOn ℝ ∞ (quotientLiftCoordinates (G := Γ) (q i)) {w : ℂ | 0 < w.im}) ∧
      ∀ i, b i =ᵐ[orbitMeasure (G := Γ) volume D] q i := by
  classical
  obtain ⟨ι, b, ev, hn, he, hf⟩ := quotientWeakLaplacian_discrete_spectrum Γ hD hDc hDo hdisj
  choose q hqs hqa using fun i ↦
    quotientWeakEigenfunction_smooth_representative Γ hD hDc hDo hdisj (b i) (ev i) (he i)
  exact ⟨ι, b, ev, q, hn, he, hf, hqs, hqa⟩

end SelbergZeta
