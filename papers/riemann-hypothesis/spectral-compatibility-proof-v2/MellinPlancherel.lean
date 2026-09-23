import NymanBeurlingFamily
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! The Mellin–Plancherel isometry from the unit scale carrier onto `L²` of the
critical line.

The change of variables `x = e^{-y}` with the half-density weight `e^{-y/2}`
carries `L²(0,1)` isometrically into `L²(ℝ)` (`logScaleLift`); composing with
Mathlib's `L²` Fourier–Plancherel isometry gives the Mellin–Plancherel
isometry. For a lifted section that is also integrable, the `L²` Fourier
transform is the classical Fourier integral, which is the Mellin transform on
the line `Re s = 1/2` in the variable `t ↦ 1/2 + 2πi t`
(`fourier_logScaleLift_eq_mellin`). Hence inner products of scale sections are
integrals of their Mellin transforms along the critical line
(`mellinPlancherel_inner_of_integrable`). -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace FourierTransform SchwartzMap ContDiff

/-- The exponential change of scale, `y ↦ e^{-y}`. -/
def expScale (y : ℝ) : ℝ := Real.exp (-y)

theorem expScale_image : expScale '' Ioi 0 = Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Real.exp_pos _, ?_⟩
    rw [expScale, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [mem_Ioi.mp hy])
  · intro hx
    refine ⟨-Real.log x, ?_, ?_⟩
    · exact mem_Ioi.mpr (neg_pos.mpr (Real.log_neg hx.1 hx.2))
    · simp [expScale, Real.exp_log hx.1]

theorem expScale_hasDerivWithinAt (y : ℝ) :
    HasDerivWithinAt expScale (-Real.exp (-y)) (Ioi 0) y := by
  have h := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  simpa [expScale, Function.comp_def] using h.hasDerivWithinAt

theorem expScale_injOn : InjOn expScale (Ioi 0) :=
  fun _ _ _ _ h => neg_injective (Real.exp_injective h)

/-- Change of variables on the unit scale interval: `∫₀¹ g = ∫₀^∞ e^{-y} g(e^{-y}) dy`. -/
theorem integral_unitScale_eq (g : ℝ → ℂ) :
    (∫ x, g x ∂unitScaleMeasure) = ∫ y in Ioi (0 : ℝ), Real.exp (-y) • g (Real.exp (-y)) := by
  change (∫ x in Ioo (0 : ℝ) 1, g x) = _
  rw [← expScale_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ => expScale_hasDerivWithinAt y) expScale_injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [expScale, abs_neg, abs_of_pos (Real.exp_pos (-y)), Complex.real_smul]
  rfl

theorem integrableOn_unitScale_iff (g : ℝ → ℂ) :
    IntegrableOn g (Ioo 0 1) ↔
      IntegrableOn (fun y : ℝ => Real.exp (-y) • g (Real.exp (-y))) (Ioi 0) := by
  rw [← expScale_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y _ => expScale_hasDerivWithinAt y) expScale_injOn]
  refine integrableOn_congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [expScale, abs_neg, abs_of_pos (Real.exp_pos (-y)), Complex.real_smul]
  rfl

/-- The half-density lift of a scale section to the log-scale line. -/
def logScaleLift (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  if 0 < y then (Real.exp (-y / 2) : ℂ) * f (Real.exp (-y)) else 0

theorem logScaleLift_measurable {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (logScaleLift f) := by
  unfold logScaleLift
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_neg.div_const 2))).mul
    (hf.comp (Real.measurable_exp.comp measurable_neg))

theorem exp_half_sq (y : ℝ) : Real.exp (-y / 2) * Real.exp (-y / 2) = Real.exp (-y) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Pointwise: the product of two lifts is the weighted pullback of the product. -/
theorem logScaleLift_conj_mul (f g : ℝ → ℂ) (y : ℝ) :
    (starRingEnd ℂ) (logScaleLift f y) * logScaleLift g y =
      (Ioi (0 : ℝ)).indicator
        (fun y => Real.exp (-y) • ((starRingEnd ℂ) (f (Real.exp (-y))) * g (Real.exp (-y)))) y := by
  unfold logScaleLift
  by_cases hy : 0 < y
  · rw [if_pos hy, if_pos hy, indicator_of_mem (mem_Ioi.mpr hy), map_mul, Complex.conj_ofReal,
      Complex.real_smul, ← exp_half_sq]
    push_cast
    ring
  · rw [if_neg hy, if_neg hy, indicator_of_notMem (fun h => hy (mem_Ioi.mp h))]
    simp

theorem logScaleLift_norm_sq (f : ℝ → ℂ) (y : ℝ) :
    ‖logScaleLift f y‖ ^ 2 =
      (Ioi (0 : ℝ)).indicator (fun y => Real.exp (-y) * ‖f (Real.exp (-y))‖ ^ 2) y := by
  have h := logScaleLift_conj_mul f f y
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  have h' := congrArg Complex.re h
  rw [Complex.ofReal_re] at h'
  rw [h']
  by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.mpr hy), indicator_of_mem (mem_Ioi.mpr hy),
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.real_smul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [indicator_of_notMem (fun h => hy (mem_Ioi.mp h)), indicator_of_notMem
      (fun h => hy (mem_Ioi.mp h))]
    simp

/-- The lift preserves square-integrability. -/
theorem logScaleLift_memLp {f : ℝ → ℂ} (hf : Measurable f)
    (h2 : MemLp f 2 unitScaleMeasure) : MemLp (logScaleLift f) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (logScaleLift_measurable hf).aestronglyMeasurable]
  have h2' := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp h2
  change IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioo 0 1) at h2'
  have h2c : IntegrableOn (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) (Ioo 0 1) volume := h2'.ofReal
  have hcv := (integrableOn_unitScale_iff (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ))).mp h2c
  have hcvr : IntegrableOn (fun y : ℝ => RCLike.re (Real.exp (-y) •
      ((‖f (Real.exp (-y))‖ ^ 2 : ℝ) : ℂ))) (Ioi 0) volume := hcv.re
  have hre : IntegrableOn (fun y : ℝ => Real.exp (-y) * ‖f (Real.exp (-y))‖ ^ 2) (Ioi 0) := by
    refine IntegrableOn.congr_fun hcvr (fun y _ => ?_) measurableSet_Ioi
    simp only [RCLike.re_to_complex, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hind := (integrable_indicator_iff measurableSet_Ioi).mpr hre
  refine hind.congr (Eventually.of_forall fun y => ?_)
  exact (logScaleLift_norm_sq f y).symm

/-- The lift is an isometry for the inner product. -/
theorem inner_logScaleLift {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 unitScaleMeasure) (hg2 : MemLp g 2 unitScaleMeasure) :
    ⟪MemLp.toLp _ (logScaleLift_memLp hf hf2), MemLp.toLp _ (logScaleLift_memLp hg hg2)⟫_ℂ =
      ⟪MemLp.toLp f hf2, MemLp.toLp g hg2⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hl : (∫ y, ⟪(MemLp.toLp _ (logScaleLift_memLp hf hf2)) y,
      (MemLp.toLp _ (logScaleLift_memLp hg hg2)) y⟫_ℂ) =
      ∫ y, (starRingEnd ℂ) (logScaleLift f y) * logScaleLift g y := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (logScaleLift_memLp hf hf2),
      MemLp.coeFn_toLp (logScaleLift_memLp hg hg2)] with y hy hy'
    rw [hy, hy', RCLike.inner_apply']
  have hr : (∫ x, ⟪(MemLp.toLp f hf2) x, (MemLp.toLp g hg2) x⟫_ℂ ∂unitScaleMeasure) =
      ∫ x, (starRingEnd ℂ) (f x) * g x ∂unitScaleMeasure := by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf2, MemLp.coeFn_toLp hg2] with x hx hx'
    rw [hx, hx', RCLike.inner_apply']
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [integral_unitScale_eq]
  simp_rw [logScaleLift_conj_mul]
  rw [integral_indicator measurableSet_Ioi]

/-- Mellin–Plancherel: the `L²` Fourier transform of the lifts preserves the
inner product of scale sections. -/
theorem mellinPlancherel_inner {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 unitScaleMeasure) (hg2 : MemLp g 2 unitScaleMeasure) :
    ⟪𝓕 (MemLp.toLp _ (logScaleLift_memLp hf hf2)),
      𝓕 (MemLp.toLp _ (logScaleLift_memLp hg hg2))⟫_ℂ =
      ⟪MemLp.toLp f hf2, MemLp.toLp g hg2⟫_ℂ := by
  rw [Lp.inner_fourier_eq, inner_logScaleLift hf hg hf2 hg2]

/-- The classical Fourier integral of a lift is the Mellin transform on the
critical line, in the variable `t ↦ 1/2 + 2πi t`, for sections vanishing
beyond the unit scale. -/
theorem fourier_logScaleLift_eq_mellin (f : ℝ → ℂ) (hf : ∀ x, 1 ≤ x → f x = 0) (t : ℝ) :
    𝓕 (logScaleLift f) t = mellin f (1 / 2 + 2 * Real.pi * t * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin,
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      (fun x hx => by rw [hf x (not_lt.mp fun h => hx.2 ⟨hx.1, h⟩), smul_zero]),
    integral_unitScale_eq]
  have h : ∀ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) • logScaleLift f y =
      (Ioi (0 : ℝ)).indicator (fun y => Real.exp (-y) •
        (((Real.exp (-y) : ℝ) : ℂ) ^ (1 / 2 + 2 * Real.pi * t * Complex.I - 1) •
          f (Real.exp (-y)))) y := by
    intro y
    unfold logScaleLift
    by_cases hy : 0 < y
    · rw [if_pos hy, indicator_of_mem (mem_Ioi.mpr hy)]
      have hpos : (0 : ℝ) < Real.exp (-y) := Real.exp_pos _
      have hcp : ((Real.exp (-y) : ℝ) : ℂ) ^ (1 / 2 + 2 * Real.pi * t * Complex.I - 1) =
          Complex.exp (((-y : ℝ) : ℂ) * (1 / 2 + 2 * Real.pi * t * Complex.I - 1)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
          Real.log_exp]
      rw [hcp]
      simp only [smul_eq_mul, Complex.real_smul]
      have hexp : (Real.exp (-y) : ℂ) *
          Complex.exp (((-y : ℝ) : ℂ) * (1 / 2 + 2 * Real.pi * t * Complex.I - 1)) =
          Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (Real.exp (-y / 2) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination (-(f (Real.exp (-y)))) * hexp
    · rw [if_neg hy, indicator_of_notMem (fun h => hy (mem_Ioi.mp h)), smul_zero]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioi]

/-! ## Identification of the `L²` transform with the classical integral

For an integrable square-integrable function the abstract `L²` Fourier
transform agrees almost everywhere with the Fourier integral. Both define the
same tempered distribution: the `L²` transform by
`Lp.fourier_toTemperedDistribution_eq`, the integral by the multiplication
formula against Schwartz functions. -/

theorem innerₗ_real_flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ :=
  LinearMap.ext₂ fun a b => by
    simp only [LinearMap.flip_apply, innerₗ_apply_apply]
    exact real_inner_comm a b

theorem continuous_innerₗ_real : Continuous fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2 := by
  simpa [innerₗ_apply_apply] using (continuous_inner : Continuous fun p : ℝ × ℝ => ⟪p.1, p.2⟫_ℝ)

/-- Multiplication formula on the line, for an integrable function against a Schwartz function. -/
theorem integral_fourier_schwartz_smul_eq {h : ℝ → ℂ} (h1 : Integrable h) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 (φ : ℝ → ℂ)) x • h x) = ∫ x, (φ : ℝ → ℂ) x • 𝓕 h x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ ℝ) (f := (φ : ℝ → ℂ)) (g := h)
    Real.continuous_fourierChar continuous_innerₗ_real φ.integrable h1
  rw [innerₗ_real_flip] at this
  exact this

theorem continuous_fourier_of_integrable {h : ℝ → ℂ} (h1 : Integrable h) : Continuous (𝓕 h) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_innerₗ_real h1

theorem fourier_toLp_eq_of_integrable {h : ℝ → ℂ} (h1 : Integrable h) (h2 : MemLp h 2 volume) :
    ((𝓕 (MemLp.toLp h h2) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 h := by
  set H : Lp ℂ 2 (volume : Measure ℝ) := MemLp.toLp h h2 with hH
  have key : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, (φ : ℝ → ℂ) x • ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x) =
      ∫ x, (φ : ℝ → ℂ) x • 𝓕 h x := by
    intro φ
    have e1 := Lp.toTemperedDistribution_apply (𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) φ
    have e2 := Lp.fourier_toTemperedDistribution_eq H
    have e3 := Lp.toTemperedDistribution_apply H (𝓕 φ)
    have e4 : (∫ x, ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x • (H : ℝ → ℂ) x) =
        ∫ x, (𝓕 (φ : ℝ → ℂ)) x • h x := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp h2] with x hx
      rw [hH, hx, SchwartzMap.fourier_coe]
    rw [← e1, ← e2, TemperedDistribution.fourier_apply, e3, e4,
      integral_fourier_schwartz_smul_eq h1 φ]
  have hloc1 : LocallyIntegrable ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) :=
    (Lp.memLp _).locallyIntegrable one_le_two
  have hloc2 : LocallyIntegrable (𝓕 h) := (continuous_fourier_of_integrable h1).locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun g hg hgs => ?_
  have hcs : HasCompactSupport fun x => ((g x : ℝ) : ℂ) := hgs.comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ fun x => ((g x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hg
  have hk := key (hcs.toSchwartzMap hcd)
  simp only [HasCompactSupport.toSchwartzMap, smul_eq_mul] at hk
  simpa only [Complex.real_smul] using hk

/-- Lifts of bounded sections are integrable. -/
theorem logScaleLift_integrable {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : Integrable (logScaleLift f) := by
  have hexp : IntegrableOn (fun y : ℝ => C * Real.exp (-(1 / 2) * y)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul C
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr hexp).mono'
    (logScaleLift_measurable hf).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  unfold logScaleLift
  by_cases hy : 0 < y
  · rw [if_pos hy, indicator_of_mem (mem_Ioi.mpr hy), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, show -(1 / 2 : ℝ) * y = -y / 2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  · rw [if_neg hy, indicator_of_notMem (fun h => hy (mem_Ioi.mp h)), norm_zero]

/-- Parseval on the critical line: inner products of bounded scale sections
are integrals of their Mellin transforms along `Re s = 1/2`. -/
theorem mellinPlancherel_inner_of_bounded {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 unitScaleMeasure) (hg2 : MemLp g 2 unitScaleMeasure)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)
    (hfv : ∀ x, 1 ≤ x → f x = 0) (hgv : ∀ x, 1 ≤ x → g x = 0) :
    ⟪MemLp.toLp f hf2, MemLp.toLp g hg2⟫_ℂ =
      ∫ t : ℝ, (starRingEnd ℂ) (mellin f (1 / 2 + 2 * Real.pi * t * Complex.I)) *
        mellin g (1 / 2 + 2 * Real.pi * t * Complex.I) := by
  rw [← mellinPlancherel_inner hf hg hf2 hg2, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_toLp_eq_of_integrable (logScaleLift_integrable hf hC)
      (logScaleLift_memLp hf hf2),
    fourier_toLp_eq_of_integrable (logScaleLift_integrable hg hD) (logScaleLift_memLp hg hg2)]
    with t ht ht'
  rw [ht, ht', RCLike.inner_apply', fourier_logScaleLift_eq_mellin f hfv,
    fourier_logScaleLift_eq_mellin g hgv]

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.fourier_toLp_eq_of_integrable
#print axioms CompactDualSpectrum.mellinPlancherel_inner_of_bounded
#print axioms CompactDualSpectrum.integral_unitScale_eq
#print axioms CompactDualSpectrum.logScaleLift_memLp
#print axioms CompactDualSpectrum.inner_logScaleLift
#print axioms CompactDualSpectrum.mellinPlancherel_inner
#print axioms CompactDualSpectrum.fourier_logScaleLift_eq_mellin
