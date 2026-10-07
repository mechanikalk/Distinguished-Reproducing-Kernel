import SelbergZeta.QuotientRellich
import SelbergZeta.QuotientWeakLaplacian
import SelbergZeta.CompactEigenvalueBounds

/-! Compact resolvent and discrete spectrum of the constructed variational
quotient Laplacian. Compactness is supplied by the proved quotient Rellich
theorem. Smooth representatives of this basis are constructed separately in
`QuotientSmoothSpectrum.lean`. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set UpperHalfPlane
open scoped InnerProductSpace ContDiff

namespace SelbergZeta

universe u v

/-- A nonnegative Hilbert eigenbasis, including membership in the operator
domain, with finitely many basis vectors below every finite spectral bound. -/
def HasDiscreteVariationalSpectrum {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : H →ₗ.[ℂ] H) : Prop :=
  ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (ev : ι → ℝ),
    (∀ i, 0 ≤ ev i) ∧
    (∀ i, ∃ hi : b i ∈ L.domain, L ⟨b i, hi⟩ = (ev i : ℂ) • b i) ∧
    ∀ M : ℝ, {i | ev i ≤ M}.Finite

/-- Combine the abstract eigenbasis and finite spectral-bound theorems before
specializing the Hilbert spaces to a quotient. -/
theorem energyOperator_discrete_spectrum {V : Type v} {H : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : V →L[ℂ] H) (hd : DenseRange j) (hc : IsCompactOperator j)
    (hj : ∀ v : V, ‖j v‖ ≤ ‖v‖) :
    HasDiscreteVariationalSpectrum (energyOperator j hd 1) := by
  obtain ⟨ι, b, ev, hn, he⟩ := energyOperator_eigenbasis j hd hc hj
  exact ⟨ι, b, ev, hn, he,
    fun M ↦ energyOperator_finite_below j hd hc b b.orthonormal ev hn he M⟩

variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
  [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ]
  {D : Set ℍ} (hD : IsFundamentalDomain Γ D volume) (hDc : IsCompact (closure D))

theorem quotientEnergyResolvent_compact (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) :
    IsCompactOperator (energyResolvent (V := quotientSobolev (G := Γ) D)
      (H := Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) (quotientSobolevInclusion (G := Γ) D)) :=
  energyResolvent_compact (V := quotientSobolev (G := Γ) D)
    (H := Lp ℂ 2 (orbitMeasure (G := Γ) volume D)) _ (quotientSobolevInclusion_compact Γ hD hDc)

/-- A nonnegative Hilbert eigenbasis with only finitely many eigenvectors
below every finite spectral bound. The operator domain condition is included. -/
theorem quotientWeakLaplacian_discrete_spectrum (hD : IsFundamentalDomain Γ D volume)
    (hDc : IsCompact (closure D)) (hDo : IsOpen D)
    (hdisj : ∀ g : Γ, g ≠ 1 → Disjoint ((g • ·) '' D) D)
    [IsFiniteMeasure (volume.restrict D)] :
    HasDiscreteVariationalSpectrum (H := Lp ℂ 2 (orbitMeasure (G := Γ) volume D))
      (quotientWeakLaplacian (G := Γ) (subgroup_action_contDiff Γ) hDo hdisj) := by
  unfold quotientWeakLaplacian
  apply energyOperator_discrete_spectrum
  · exact quotientSobolevInclusion_compact Γ hD hDc
  · exact quotientSobolevInclusion_contracts (G := Γ) D

end SelbergZeta
