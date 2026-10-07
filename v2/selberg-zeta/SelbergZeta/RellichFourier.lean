import SelbergZeta.LocalizedFourierCompact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
A quantitative Rellich criterion: a bounded inclusion with a fixed spatial
cutoff and uniformly bounded first Fourier moment is compact. Compactness is
derived from explicit compact kernel approximations in operator norm.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set FourierTransform
open scoped SchwartzMap ContDiff Topology

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_schwartz_frequency_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : 𝓢(E, ℂ), ∀ x : E, ‖1 - χ x‖ ≤ δ * ‖x‖ := by
  let b : ContDiffBump (0 : E) :=
    { rIn := δ⁻¹
      rOut := 2 * δ⁻¹
      rIn_pos := inv_pos.mpr hδ
      rIn_lt_rOut := by nlinarith [inv_pos.mpr hδ] }
  have hc : HasCompactSupport (fun x : E ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let χ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨χ, fun x ↦ ?_⟩
  change ‖1 - (b x : ℂ)‖ ≤ δ * ‖x‖
  by_cases hx : ‖x‖ ≤ δ⁻¹
  · have hb : b x = 1 := b.one_of_mem_closedBall (by simpa [b] using hx)
    simp only [hb, Complex.ofReal_one, sub_self, norm_zero]
    positivity
  · have hb0 : 0 ≤ b x := b.nonneg
    have hb1 : b x ≤ 1 := b.le_one
    have hr : 1 ≤ δ * ‖x‖ := by
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hx) hδ.le
      rwa [mul_inv_cancel₀ hδ.ne'] at hh
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hb1)]
    linarith

theorem schwartzCutoffL2_error (χ : 𝓢(E, ℂ)) {δ : ℝ}
    (hχ : ∀ x : E, ‖1 - χ x‖ ≤ δ * ‖x‖)
    (u w : Lp ℂ 2 (volume : Measure E))
    (hw : w =ᵐ[volume] fun x : E ↦ (‖x‖ : ℂ) * u x) :
    ‖u - schwartzCutoffL2 χ u‖ ≤ δ * ‖w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub u (schwartzCutoffL2 χ u), schwartzCutoffL2_ae χ u, hw]
    with x hs hc hwx
  rw [hs, Pi.sub_apply, hc, hwx, ← one_sub_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg x)]
  calc
    _ ≤ (δ * ‖x‖) * ‖u x‖ := mul_le_mul_of_nonneg_right (hχ x) (norm_nonneg _)
    _ = _ := mul_assoc _ _ _

/-- Rellich compactness for a bounded family of spatially localized H¹ data,
expressed by its first Fourier moment. No compact operator is a hypothesis. -/
theorem localized_fourier_moment_compact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : V →L[ℂ] Lp ℂ 2 (volume : Measure E)) (ψ : 𝓢(E, ℂ))
    (hs : ∀ v, schwartzCutoffL2 ψ (j v) = j v)
    {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ v : V, ∃ w : Lp ℂ 2 (volume : Measure E),
      w =ᵐ[volume] (fun x : E ↦ (‖x‖ : ℂ) * (𝓕 (j v) : Lp ℂ 2 volume) x) ∧
      ‖w‖ ≤ C * ‖v‖) : IsCompactOperator j := by
  let F := (fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))).comp j
  have hF : IsCompactOperator F := by
    apply isClosed_setOf_isCompactOperator.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := ε / (2 * (C + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨χ, hχ⟩ := exists_schwartz_frequency_cutoff (E := E) hδ
    let A := (schwartzCutoffL2CLM χ).comp F
    have hA : IsCompactOperator A := by
      have he : A = ((schwartzCutoffL2CLM χ).comp
          ((fourierCLM ℂ (Lp ℂ 2 (volume : Measure E))).comp
            (schwartzCutoffL2CLM ψ))).comp j := by
        apply ContinuousLinearMap.ext
        intro v
        change schwartzCutoffL2 χ (𝓕 (j v)) =
          schwartzCutoffL2 χ (𝓕 (schwartzCutoffL2 ψ (j v)))
        rw [hs]
      rw [he]
      exact (schwartzCutoff_fourier_compact χ ψ).comp_clm j
    refine ⟨A, hA, ?_⟩
    have he : ‖F - A‖ ≤ δ * C := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ.le hC)
      intro v
      obtain ⟨w, hwe, hwn⟩ := hw v
      exact (schwartzCutoffL2_error χ hχ (𝓕 (j v)) w hwe).trans
        ((mul_le_mul_of_nonneg_left hwn hδ.le).trans_eq (mul_assoc _ _ _).symm)
    rw [dist_eq_norm]
    apply he.trans_lt
    dsimp [δ]
    have hd : 0 < 2 * (C + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith
  have he : j = (fourierInvCLM ℂ (Lp ℂ 2 (volume : Measure E))).comp F := by
    apply ContinuousLinearMap.ext
    intro v
    change j v = (𝓕⁻ (𝓕 (j v) : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E))
    rw [fourierInv_fourier_eq]
  rw [he]
  exact hF.clm_comp _

end SelbergZeta
