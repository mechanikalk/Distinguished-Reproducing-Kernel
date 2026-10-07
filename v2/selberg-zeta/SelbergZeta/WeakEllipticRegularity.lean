import SelbergZeta.WeakLaplacianFourier

/-!
Genuine whole-space L² elliptic regularity: if an L² function has an L²
distributional Laplacian, then every first and second distributional
directional derivative is represented by an L² function. The derivative
representatives are constructed by inverse Fourier transform. This result
does not yet localize the equation on quotient charts.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MeasureTheory Set FourierTransform
open scoped SchwartzMap ContDiff LineDeriv Laplacian

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem quadraticWeight_memLp_multiplier (u : Lp ℂ 2 (volume : Measure E))
    (hw : MemLp (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) * u x) 2 volume)
    {a : E → ℂ} (ha : Continuous a) {C : ℝ}
    (hC : ∀ x, ‖a x‖ ≤ C * (1 + ‖x‖ ^ 2)) :
    MemLp (fun x ↦ a x * u x) 2 volume := by
  apply (((Lp.memLp u).norm.add hw.norm).const_mul C).mono'
    (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
  filter_upwards [] with x
  calc
    ‖a x * u x‖ = ‖a x‖ * ‖u x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖x‖ ^ 2)) * ‖u x‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    _ = C * (‖u x‖ + ‖((‖x‖ ^ 2 : ℝ) : ℂ) * u x‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      ring

theorem quadraticWeight_memLp_linear (u : Lp ℂ 2 (volume : Measure E))
    (hw : MemLp (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) * u x) 2 volume) (e : E) :
    MemLp (fun x ↦ (inner ℝ x e : ℂ) * u x) 2 volume := by
  apply quadraticWeight_memLp_multiplier u hw (by fun_prop) (C := ‖e‖)
  intro x
  rw [Complex.norm_real]
  calc
    ‖inner ℝ x e‖ ≤ ‖x‖ * ‖e‖ := norm_inner_le_norm x e
    _ ≤ (1 + ‖x‖ ^ 2) * ‖e‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [sq_nonneg (‖x‖ - 1)]
    _ = ‖e‖ * (1 + ‖x‖ ^ 2) := mul_comm _ _

theorem quadraticWeight_memLp_quadratic (u : Lp ℂ 2 (volume : Measure E))
    (hw : MemLp (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) * u x) 2 volume) (e d : E) :
    MemLp (fun x ↦ ((inner ℝ x e : ℂ) * (inner ℝ x d : ℂ)) * u x) 2 volume := by
  apply quadraticWeight_memLp_multiplier u hw (by fun_prop) (C := ‖e‖ * ‖d‖)
  intro x
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  calc
    ‖inner ℝ x e‖ * ‖inner ℝ x d‖ ≤ (‖x‖ * ‖e‖) * (‖x‖ * ‖d‖) :=
      mul_le_mul (norm_inner_le_norm x e) (norm_inner_le_norm x d)
        (norm_nonneg _) (by positivity)
    _ = (‖e‖ * ‖d‖) * ‖x‖ ^ 2 := by ring
    _ ≤ (‖e‖ * ‖d‖) * (1 + ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem L2_representative_of_fourier_multiplier
    (u : Lp ℂ 2 (volume : Measure E)) (T : 𝓢'(E, ℂ)) (c : ℂ)
    {a : E → ℂ} (ha : a.HasTemperateGrowth)
    (hm : MemLp (fun x ↦ a x * (𝓕 u : Lp ℂ 2 volume) x) 2 volume)
    (hT : 𝓕 T = c • TemperedDistribution.smulLeftCLM ℂ a
      ((𝓕 u : Lp ℂ 2 volume) : 𝓢'(E, ℂ))) :
    ∃ v : Lp ℂ 2 (volume : Measure E), (v : 𝓢'(E, ℂ)) = T := by
  let w := hm.toLp (fun x ↦ a x * (𝓕 u : Lp ℂ 2 volume) x)
  refine ⟨𝓕⁻ (c • w), ?_⟩
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  have hcw : ((c • w : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) = c • (w : 𝓢'(E, ℂ)) :=
    (Lp.toTemperedDistributionCLM ℂ volume 2).map_smul c w
  rw [hcw, temperedMultiplier_toLp ha (𝓕 u) hm, ← hT, fourierInv_fourier_eq]

/-- Existence of the first weak derivative, not just an estimate on a
pre-existing classical derivative. -/
theorem weakLaplacian_firstDerivative_L2 (u f : Lp ℂ 2 (volume : Measure E))
    (h : Δ (u : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ))) (e : E) :
    ∃ v : Lp ℂ 2 (volume : Measure E), (v : 𝓢'(E, ℂ)) = ∂_{e} (u : 𝓢'(E, ℂ)) := by
  have hw := weakLaplacian_fourier_weight_memLp u f h
  apply L2_representative_of_fourier_multiplier u _ (2 * (Real.pi : ℂ) * Complex.I)
    (a := fun x ↦ (inner ℝ x e : ℂ)) (by fun_prop)
    (quadraticWeight_memLp_linear (𝓕 u) hw e)
  rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]

/-- The Fourier symbol of a mixed weak second derivative. -/
theorem weakSecondDerivative_fourier (T : 𝓢'(E, ℂ)) (e d : E) :
    𝓕 (∂_{d} (∂_{e} T)) = (2 * (Real.pi : ℂ) * Complex.I) ^ 2 •
      TemperedDistribution.smulLeftCLM ℂ
        (fun x ↦ (inner ℝ x e : ℂ) * (inner ℝ x d : ℂ)) (𝓕 T) := by
  rw [TemperedDistribution.fourier_lineDerivOp_eq,
    TemperedDistribution.fourier_lineDerivOp_eq, map_smul, smul_smul,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop), pow_two]
  rfl

/-- Whole-space H² regularity for arbitrary L² distributional solutions. -/
theorem weakLaplacian_secondDerivative_L2 (u f : Lp ℂ 2 (volume : Measure E))
    (h : Δ (u : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ))) (e d : E) :
    ∃ v : Lp ℂ 2 (volume : Measure E), (v : 𝓢'(E, ℂ)) = ∂_{d} (∂_{e} (u : 𝓢'(E, ℂ))) := by
  have hw := weakLaplacian_fourier_weight_memLp u f h
  apply L2_representative_of_fourier_multiplier u _ ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)
    (a := fun x ↦ (inner ℝ x e : ℂ) * (inner ℝ x d : ℂ)) (by fun_prop)
    (quadraticWeight_memLp_quadratic (𝓕 u) hw e d)
  rw [weakSecondDerivative_fourier, Lp.fourier_toTemperedDistribution_eq]

end SelbergZeta
