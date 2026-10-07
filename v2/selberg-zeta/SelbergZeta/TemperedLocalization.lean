import SelbergZeta.WeakEllipticRegularity

/-!
Localization of weak derivatives by smooth compactly supported cutoffs.
The distributional product rule is proved on Schwartz tests. Equality on
compactly supported local tests suffices after multiplying by a cutoff.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set FourierTransform
open scoped SchwartzMap ContDiff LineDeriv Laplacian

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schwartz_cutoff_product_derivative (χ φ : 𝓢(E, ℂ)) (e : E) :
    ∂_{e} (SchwartzMap.smulLeftCLM ℂ χ φ) =
      SchwartzMap.smulLeftCLM ℂ (∂_{e} χ : 𝓢(E, ℂ)) φ + SchwartzMap.smulLeftCLM ℂ χ (∂_{e} φ) := by
  have heq : (SchwartzMap.smulLeftCLM ℂ χ φ : E → ℂ) = fun x ↦ χ x * φ x := by
    ext x
    simp [χ.hasTemperateGrowth, smul_eq_mul]
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, heq, SchwartzMap.add_apply,
    SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (∂_{e} χ).hasTemperateGrowth, smul_eq_mul]
  change (fderiv ℝ ((χ : E → ℂ) * (φ : E → ℂ)) x) e = _
  rw [fderiv_mul χ.differentiableAt φ.differentiableAt]
  simp [ContinuousLinearMap.add_apply, smul_eq_mul, mul_comm, add_comm]

theorem tempered_cutoff_product_derivative (χ : 𝓢(E, ℂ)) (T : 𝓢'(E, ℂ)) (e : E) :
    ∂_{e} (TemperedDistribution.smulLeftCLM ℂ χ T) =
      TemperedDistribution.smulLeftCLM ℂ (∂_{e} χ : 𝓢(E, ℂ)) T +
        TemperedDistribution.smulLeftCLM ℂ χ (∂_{e} T) := by
  ext φ
  simp [schwartz_cutoff_product_derivative, TemperedDistribution.lineDerivOp_apply_apply]

theorem tempered_cutoff_second_derivative (χ : 𝓢(E, ℂ)) (T : 𝓢'(E, ℂ)) (e : E) :
    ∂_{e} (∂_{e} (TemperedDistribution.smulLeftCLM ℂ χ T)) =
      TemperedDistribution.smulLeftCLM ℂ (∂_{e} (∂_{e} χ) : 𝓢(E, ℂ)) T +
        (2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ (∂_{e} χ : 𝓢(E, ℂ)) (∂_{e} T) +
        TemperedDistribution.smulLeftCLM ℂ χ (∂_{e} (∂_{e} T)) := by
  rw [tempered_cutoff_product_derivative, LineDeriv.lineDerivOp_add,
    tempered_cutoff_product_derivative, tempered_cutoff_product_derivative, two_smul]
  abel

def locallyEqualTempered (Ω : Set E) (T S : 𝓢'(E, ℂ)) : Prop :=
  ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ω → T φ = S φ

theorem tempered_cutoff_of_local_eq {Ω : Set E} {T S : 𝓢'(E, ℂ)}
    (h : locallyEqualTempered Ω T S) (χ : 𝓢(E, ℂ))
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    TemperedDistribution.smulLeftCLM ℂ χ T = TemperedDistribution.smulLeftCLM ℂ χ S := by
  ext φ
  apply h (SchwartzMap.smulLeftCLM ℂ χ φ)
  · simpa only [SchwartzMap.smulLeftCLM_apply χ.hasTemperateGrowth] using
      (HasCompactSupport.smul_right (f' := (φ : E → ℂ)) hc)
  · simpa only [SchwartzMap.smulLeftCLM_apply χ.hasTemperateGrowth] using
      (tsupport_smul_subset_left (χ : E → ℂ) (φ : E → ℂ)).trans hs

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def schwartzCutoffL2 (χ : 𝓢(E, ℂ)) (u : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  (χ.toLp ⊤ volume) • u

theorem schwartzCutoffL2_tempered (χ : 𝓢(E, ℂ)) (u : Lp ℂ 2 (volume : Measure E)) :
    (schwartzCutoffL2 χ u : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ χ (u : 𝓢'(E, ℂ)) :=
  Lp.toTemperedDistribution_smul_eq χ.hasTemperateGrowth (χ.memLp ⊤ volume) u

theorem schwartzCutoffL2_ae (χ : 𝓢(E, ℂ)) (u : Lp ℂ 2 (volume : Measure E)) :
    schwartzCutoffL2 χ u =ᵐ[volume] fun x ↦ χ x * u x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (χ.toLp ⊤ volume) u,
    χ.coeFn_toLp ⊤ volume] with x hx hχ
  simpa [schwartzCutoffL2, hχ, smul_eq_mul] using hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- The explicit commutator formula used for local elliptic regularity. -/
theorem tempered_cutoff_laplacian {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (χ : 𝓢(E, ℂ)) (T : 𝓢'(E, ℂ)) :
    Δ (TemperedDistribution.smulLeftCLM ℂ χ T) =
      (∑ i, (TemperedDistribution.smulLeftCLM ℂ (∂_{b i} (∂_{b i} χ) : 𝓢(E, ℂ)) T +
        (2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ (∂_{b i} χ : 𝓢(E, ℂ)) (∂_{b i} T))) +
      TemperedDistribution.smulLeftCLM ℂ χ (Δ T) := by
  rw [TemperedDistribution.laplacian_eq_sum b, TemperedDistribution.laplacian_eq_sum b,
    map_sum]
  simp_rw [tempered_cutoff_second_derivative]
  exact Finset.sum_add_distrib

end SelbergZeta
