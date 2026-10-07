import SelbergZeta.ResolventSpectrum

/-! Compactness forces only finitely many orthonormal eigenvectors above any
positive resolvent threshold. Consequently a nonnegative energy operator has
only finitely many eigenvectors below any finite spectral bound. This is the
abstract compactness conclusion, before constructing the quotient Sobolev embedding.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace

namespace SelbergZeta

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A compact operator cannot carry infinitely many orthonormal eigenvectors
to mutually separated vectors of norm bounded below. -/
theorem compact_eigenvalues_finite_above (R : E →L[ℂ] E) (hc : IsCompactOperator R)
    (b : ι → E) (hb : Orthonormal ℂ b) (ev : ι → ℝ)
    (he : ∀ i, R (b i) = (ev i : ℂ) • b i) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ |ev i|}.Finite := by
  classical
  let S := {i | ε ≤ |ev i|}
  obtain ⟨K, hK, hRK⟩ := hc.image_closedBall_subset_compact (f := R.toLinearMap) 1
  obtain ⟨C, hC, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 3)
    (by positivity)
  have hsep (i j : S) (hij : (i : ι) ≠ j) : ε ≤ dist (R (b i)) (R (b j)) := by
    have horth : inner ℂ (R (b i)) (R (b j)) = 0 := by
      rw [he, he, inner_smul_left, inner_smul_right, hb.2 hij, mul_zero, mul_zero]
    have hn (i : ι) : ‖R (b i)‖ = |ev i| := by
      rw [he, norm_smul, hb.1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsq := norm_sub_sq (𝕜 := ℂ) (R (b i)) (R (b j))
    rw [horth, hn, hn] at hsq
    simp only [map_zero, mul_zero, sub_zero] at hsq
    rw [dist_eq_norm]
    have hi := i.property
    change ε ≤ |ev i| at hi
    nlinarith [sq_nonneg |ev j|, norm_nonneg (R (b i) - R (b j))]
  have hcenters (i : S) : ∃ c : C, dist (R (b i)) c < ε / 3 := by
    have hm : b i ∈ Metric.closedBall (0 : E) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hb.1] using le_rfl (a := (1 : ℝ))
    obtain ⟨c, hcC, hcball⟩ := Set.mem_iUnion₂.mp (hcover (hRK ⟨b i, hm, rfl⟩))
    exact ⟨⟨c, hcC⟩, hcball⟩
  choose c hdist using hcenters
  have hinj : Function.Injective c := by
    intro i j heq
    apply Subtype.ext
    by_contra hij
    have hlow := hsep i j hij
    have hdj : dist (c i : E) (R (b j)) < ε / 3 := by
      rw [heq, dist_comm]
      exact hdist j
    have hhigh : dist (R (b i)) (R (b j)) < ε / 3 + ε / 3 :=
      lt_of_le_of_lt (dist_triangle (R (b i)) (c i : E) (R (b j)))
        (add_lt_add (hdist i) hdj)
    linarith
  letI : Finite C := hC
  letI : Finite S := Finite.of_injective c hinj
  exact Set.toFinite S

/-- Finite multiplicity and absence of finite accumulation, expressed for any
orthonormal family of nonnegative energy eigenvectors. -/
theorem energyOperator_finite_below [CompleteSpace E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (j : V →L[ℂ] E) (hd : DenseRange j) (hc : IsCompactOperator j)
    (b : ι → E) (hb : Orthonormal ℂ b) (ev : ι → ℝ) (hn : ∀ i, 0 ≤ ev i)
    (he : ∀ i, ∃ hi : b i ∈ (energyOperator j hd 1).domain,
      energyOperator j hd 1 ⟨b i, hi⟩ = (ev i : ℂ) • b i) (M : ℝ) :
    {i | ev i ≤ M}.Finite := by
  have heR (i : ι) : energyResolvent j (b i) = (((ev i + 1)⁻¹ : ℝ) : ℂ) • b i := by
    have hz : (ev i : ℂ) + (1 : ℝ) ≠ 0 := by
      have hp : 0 < ev i + 1 := by linarith [hn i]
      exact_mod_cast hp.ne'
    have hm := (mem_partialEigenspace (energyOperator j hd 1) (ev i) (b i)).mpr (he i)
    rw [energyOperator, resolventOperator_eigenspace _ _ _ _ hz,
      Module.End.mem_eigenspace_iff] at hm
    simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one] using hm
  have hfin := compact_eigenvalues_finite_above (energyResolvent j)
    (energyResolvent_compact j hc) b hb (fun i ↦ (ev i + 1)⁻¹) heR
    (ε := (max M 0 + 1)⁻¹) (by positivity)
  apply hfin.subset
  intro i hi
  change ev i ≤ M at hi
  change (max M 0 + 1)⁻¹ ≤ |(ev i + 1)⁻¹|
  rw [abs_of_pos (inv_pos.mpr (by linarith [hn i]))]
  apply inv_anti₀ (by linarith [hn i])
  have hM := le_max_left M 0
  linarith [hi]

end SelbergZeta
