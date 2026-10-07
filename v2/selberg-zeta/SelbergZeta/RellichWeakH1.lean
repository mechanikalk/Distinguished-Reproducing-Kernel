import SelbergZeta.RellichFourier

/-!
Rellich compactness from actual L² distributional first derivatives. The
Fourier-moment estimate is proved from the weak derivative equations.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set FourierTransform
open scoped SchwartzMap ContDiff LineDeriv InnerProductSpace

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weakDerivative_fourier_ae (u g : Lp ℂ 2 (volume : Measure E)) (e : E)
    (hg : ∂_{e} (u : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) :
    (fun x : E ↦ (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x e : ℂ) *
      (𝓕 u : Lp ℂ 2 volume) x) =ᵐ[volume] (𝓕 g : Lp ℂ 2 volume) := by
  apply temperedMultiplier_eq_ae (by fun_prop)
  rw [← Lp.fourier_toTemperedDistribution_eq g, ← hg,
    TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]
  have he := TemperedDistribution.smulLeftCLM_smul (F := ℂ)
    (g := fun x : E ↦ (inner ℝ x e : ℂ)) (by fun_prop)
    (2 * (Real.pi : ℂ) * Complex.I)
  exact congrArg (fun A ↦ A ((𝓕 u : Lp ℂ 2 volume) : 𝓢'(E, ℂ))) he

theorem weakDerivative_fourier_bound (u g : Lp ℂ 2 (volume : Measure E)) (e : E)
    (hg : ∂_{e} (u : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) :
    ∀ᵐ x ∂volume, ‖inner ℝ x e‖ * ‖(𝓕 u : Lp ℂ 2 volume) x‖ ≤
      ‖(𝓕 g : Lp ℂ 2 volume) x‖ := by
  filter_upwards [weakDerivative_fourier_ae u g e hg] with x hx
  have hn := congrArg norm hx
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one] at hn
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
  calc
    _ ≤ (2 * Real.pi) * (‖inner ℝ x e‖ * ‖(𝓕 u : Lp ℂ 2 volume) x‖) := by
      nlinarith [mul_nonneg (norm_nonneg (inner ℝ x e))
        (norm_nonneg ((𝓕 u : Lp ℂ 2 volume) x))]
    _ = _ := by simpa only [mul_assoc] using hn

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem orthonormalBasis_norm_le_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (x : E) : ‖x‖ ≤ ∑ i, ‖inner ℝ x (b i)‖ := by
  calc
    ‖x‖ = ‖∑ i, inner ℝ (b i) x • b i‖ := congrArg norm (b.sum_repr' x).symm
    _ ≤ ∑ i, ‖inner ℝ (b i) x • b i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul, b.orthonormal.1, mul_one, real_inner_comm]

theorem lp_finset_sum_ae {ι : Type*} (t : Finset ι)
    (f : ι → Lp ℝ 2 (volume : Measure E)) :
    (∑ i ∈ t, f i : Lp ℝ 2 (volume : Measure E)) =ᵐ[volume]
      fun x ↦ ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℝ 2 (volume : Measure E))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ t, f j), ih] with x hx ht
    simp only [hx, Pi.add_apply, ht]

theorem weakH1_fourier_moment {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : Lp ℂ 2 (volume : Measure E))
    (g : ι → Lp ℂ 2 (volume : Measure E))
    (hg : ∀ i, ∂_{b i} (u : 𝓢'(E, ℂ)) = (g i : 𝓢'(E, ℂ))) :
    ∃ w : Lp ℂ 2 (volume : Measure E),
      w =ᵐ[volume] (fun x : E ↦ (‖x‖ : ℂ) * (𝓕 u : Lp ℂ 2 volume) x) ∧
      ‖w‖ ≤ ∑ i, ‖g i‖ := by
  let s (i : ι) : Lp ℝ 2 (volume : Measure E) :=
    (Lp.memLp (𝓕 (g i) : Lp ℂ 2 volume)).norm.toLp
      (fun x ↦ ‖(𝓕 (g i) : Lp ℂ 2 volume) x‖)
  have hs (i : ι) : s i =ᵐ[volume] fun x ↦ ‖(𝓕 (g i) : Lp ℂ 2 volume) x‖ :=
    (Lp.memLp (𝓕 (g i) : Lp ℂ 2 volume)).norm.coeFn_toLp
  have hsn (i : ι) : ‖s i‖ = ‖g i‖ := by
    dsimp only [s]
    rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def, Lp.norm_fourier_eq]
  have hsum : (∑ i, s i : Lp ℝ 2 (volume : Measure E)) =ᵐ[volume] fun x ↦ ∑ i, ‖(𝓕 (g i) : Lp ℂ 2 volume) x‖ := by
    filter_upwards [lp_finset_sum_ae Finset.univ s, ae_all_iff.mpr hs] with x hx hxs
    simp only [hx, hxs]
  have hbound : ∀ᵐ x ∂volume, ‖(‖x‖ : ℂ) * (𝓕 u : Lp ℂ 2 volume) x‖ ≤
      ‖(∑ i, s i) x‖ := by
    filter_upwards [hsum, ae_all_iff.mpr (fun i ↦ weakDerivative_fourier_bound u (g i) (b i) (hg i))]
      with x hx hxi
    rw [hx, Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ ↦ norm_nonneg _)), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
    calc
      _ ≤ (∑ i, ‖inner ℝ x (b i)‖) * ‖(𝓕 u : Lp ℂ 2 volume) x‖ :=
        mul_le_mul_of_nonneg_right (orthonormalBasis_norm_le_sum b x) (norm_nonneg _)
      _ = ∑ i, ‖inner ℝ x (b i)‖ * ‖(𝓕 u : Lp ℂ 2 volume) x‖ := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ hxi i)
  have hm : MemLp (fun x : E ↦ (‖x‖ : ℂ) * (𝓕 u : Lp ℂ 2 volume) x) 2 volume :=
    (Lp.memLp (∑ i, s i)).norm.mono' ((by fun_prop : Continuous (fun x : E ↦ (‖x‖ : ℂ))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 u : Lp ℂ 2 volume))) hbound
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  calc
    ‖hm.toLp _‖ ≤ ‖∑ i, s i‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [hm.coeFn_toLp, hbound] with x hx hb
      rwa [hx])
    _ ≤ ∑ i, ‖s i‖ := norm_sum_le _ _
    _ = _ := by simp only [hsn]

/-- The compactly supported weak H¹ embedding is compact. -/
theorem localized_weakH1_compact {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (b : OrthonormalBasis ι ℝ E)
    (j : V →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (g : ι → V →L[ℂ] Lp ℂ 2 (volume : Measure E)) (ψ : 𝓢(E, ℂ))
    (hs : ∀ v, schwartzCutoffL2 ψ (j v) = j v)
    (hg : ∀ v i, ∂_{b i} (j v : 𝓢'(E, ℂ)) = (g i v : 𝓢'(E, ℂ))) :
    IsCompactOperator j := by
  apply localized_fourier_moment_compact j ψ hs (C := ∑ i, ‖g i‖)
    (Finset.sum_nonneg (fun i _ ↦ norm_nonneg _))
  intro v
  obtain ⟨w, hw, hwn⟩ := weakH1_fourier_moment b (j v) (fun i ↦ g i v) (hg v)
  refine ⟨w, hw, hwn.trans ?_⟩
  calc
    _ ≤ ∑ i, ‖g i‖ * ‖v‖ := Finset.sum_le_sum (fun i _ ↦ (g i).le_opNorm v)
    _ = _ := (Finset.sum_mul _ _ _).symm

end SelbergZeta
