import PerronContourShift

/-! The smoothed Möbius mean value under RH.

`perron_smoothed_moebius` at `s = 1` gives
`log N · Σ_{n≤N} μ(n)(1 − log n/log N)/n = ∫_{Re w = δ} N^w/(w² ζ(1+w))`.
Moving the line to `Re w = −η < 0` crosses the point `w = 0`, where
`1/ζ(1+w) = w + O(w²)` turns the double pole of the kernel into a simple pole
of residue `1`. The residue is extracted without a residue theorem: the
kernel `((eN)^w − N^w)/w²` has the same principal part at `0`, and its line
integrals are known exactly on both sides from the Perron kernel identity
(`perron_kernel_integral`, and its mirror image `perron_kernel_integral_neg`
for negative abscissa). The difference is holomorphic across `0` and the
strip lemma `vertical_line_integral_shift` applies to it.

Result (`tendsto_log_mul_moebiusSmoothedSum_one`): under RH,
`log N · Σ_{n≤N} μ(n)(1 − log n/log N)/n → 1`, with an error `O(N^{-η})`.
In particular the smoothed Möbius mean `Σ_{n≤N} μ(n)(1 − log n/log N)/n`
tends to `0`. This is the `A_N(1)` input of the Báez-Duarte estimate. -/

namespace CompactDualSpectrum

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform

/-! ## The mirrored Perron kernel -/

theorem perronLine_ne_zero' {c : ℝ} (hc : c ≠ 0) (t : ℝ) : perronLine c t ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [perronLine_re, Complex.zero_re] at this
  exact hc this

/-- The Perron kernel identity on a line of negative abscissa:
`∫ x^{c+2πit}/(c+2πit)² dt = log⁺(1/x)`. -/
theorem perron_kernel_integral_neg {c : ℝ} (hc : c < 0) {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ, (x : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2) =
      ((max (-Real.log x) 0 : ℝ) : ℂ) := by
  have hc' : 0 < -c := neg_pos.mpr hc
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℂ, P = fun u => perronProfile (-c) (-u) := ⟨_, rfl⟩
  have hPc : Continuous P := hP ▸ (perronProfile_continuous (-c)).comp continuous_neg
  have hPi : Integrable P := hP ▸ (perronProfile_integrable hc').comp_neg
  have hFP : ∀ t, 𝓕 P t = 1 / (perronLine c t) ^ 2 := by
    intro t
    rw [hP, ← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg,
      fourier_perronProfile hc', perronLine_neg, neg_sq]
  have hFPi : Integrable (𝓕 P) := by
    have := (fourier_perronProfile_integrable hc').comp_neg
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    show 𝓕 (perronProfile (-c)) (-t) = 𝓕 P t
    rw [hFP, fourier_perronProfile hc', perronLine_neg, neg_sq]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log x := ⟨_, rfl⟩
  have hinv := congrFun (hPc.fourierInv_fourier_eq hPi hFPi) u
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hpt : ∀ t : ℝ, (x : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2 =
      ((Real.exp (c * u) : ℝ) : ℂ) •
        (Complex.exp (↑(-2 * Real.pi * t * -u) * Complex.I) • 𝓕 P t) := by
    intro t
    rw [hFP t, smul_eq_mul, smul_eq_mul,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, ← hu,
      Complex.ofReal_exp, div_eq_mul_one_div, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [perronLine]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_smul, hinv, hP]
  simp only [perronProfile, smul_eq_mul]
  rw [← Complex.ofReal_mul]
  congr 1
  rw [show -(-c) * -u = -(c * u) by ring, mul_comm (max (-u) 0), ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul, hu]

theorem perronKernel_inv_sq_integrable {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun t : ℝ => 1 / (perronLine c t) ^ 2) := by
  rcases lt_or_gt_of_ne hc with h | h
  · have := (fourier_perronProfile_integrable (neg_pos.mpr h)).comp_neg
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    show 𝓕 (perronProfile (-c)) (-t) = _
    rw [fourier_perronProfile (neg_pos.mpr h), perronLine_neg, neg_sq]
  · exact (fourier_perronProfile_integrable h).congr
      (Filter.Eventually.of_forall fun t => fourier_perronProfile h t)

theorem perronKernel_integrable {c : ℝ} (hc : c ≠ 0) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => (x : ℂ) ^ (perronLine c t) / (perronLine c t) ^ 2) := by
  refine ((perronKernel_inv_sq_integrable hc).norm.const_mul (x ^ c)).mono' ?_
    (Filter.Eventually.of_forall fun t => ?_)
  · have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    refine Continuous.aestronglyMeasurable ?_
    exact ((perronLine_continuous c).const_cpow (Or.inl hx0)).div ((perronLine_continuous c).pow 2)
      (fun t => pow_ne_zero _ (perronLine_ne_zero' hc t))
  · rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx, perronLine_re, norm_div,
      norm_one, norm_pow, div_eq_mul_one_div]

theorem integrable_perronLine_of_integrable_line {F : ℂ → ℂ} {σ : ℝ}
    (h : Integrable (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I))) :
    Integrable (fun t : ℝ => F (perronLine σ t)) := by
  have := h.comp_mul_left' (R := 2 * Real.pi) (by positivity)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  show F ((σ : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * I) = F (perronLine σ t)
  congr 1
  unfold perronLine
  push_cast
  ring

theorem integrable_line_of_integrable_perronLine {F : ℂ → ℂ} {σ : ℝ}
    (h : Integrable (fun t : ℝ => F (perronLine σ t))) :
    Integrable (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) := by
  have := h.comp_mul_left' (R := 1 / (2 * Real.pi)) (by positivity)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  show F (perronLine σ (1 / (2 * Real.pi) * y)) = _
  rw [perronLine_inv_two_pi]

/-! ## A kernel with residue `1` at the origin -/

/-- `((eN)^w − N^w)/w²`: a simple pole at `w = 0` with residue `1`, absolutely
integrable on every vertical line. -/
noncomputable def unitResidueKernel (N : ℕ) (w : ℂ) : ℂ :=
  ((Real.exp 1 * N : ℝ) : ℂ) ^ w / w ^ 2 - (N : ℂ) ^ w / w ^ 2

theorem unitResidueKernel_integrable {c : ℝ} (hc : c ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun t : ℝ => unitResidueKernel N (perronLine c t)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have heN : (0 : ℝ) < Real.exp 1 * N := by positivity
  unfold unitResidueKernel
  refine (perronKernel_integrable hc heN).sub ?_
  have := perronKernel_integrable hc hN0
  simpa using this

theorem unitResidueKernel_integral_pos {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    ∫ t : ℝ, unitResidueKernel N (perronLine c t) = 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have heN : (0 : ℝ) < Real.exp 1 * N := by positivity
  have h2 := perron_kernel_integral hc hN0
  simp only [Complex.ofReal_natCast] at h2
  unfold unitResidueKernel
  rw [integral_sub (perronKernel_integrable hc.ne' heN)
    (by simpa using perronKernel_integrable hc.ne' hN0), perron_kernel_integral hc heN, h2,
    Real.log_mul (Real.exp_pos 1).ne' hN0.ne', Real.log_exp, max_eq_left (by linarith),
    max_eq_left hlogN]
  push_cast
  ring

theorem unitResidueKernel_integral_neg {c : ℝ} (hc : c < 0) {N : ℕ} (hN : 1 ≤ N) :
    ∫ t : ℝ, unitResidueKernel N (perronLine c t) = 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have heN : (0 : ℝ) < Real.exp 1 * N := by positivity
  have h2 := perron_kernel_integral_neg hc hN0
  simp only [Complex.ofReal_natCast] at h2
  unfold unitResidueKernel
  rw [integral_sub (perronKernel_integrable hc.ne heN)
    (by simpa using perronKernel_integrable hc.ne hN0), perron_kernel_integral_neg hc heN, h2,
    Real.log_mul (Real.exp_pos 1).ne' hN0.ne', Real.log_exp, max_eq_right (by linarith),
    max_eq_right (by linarith)]
  simp

theorem unitResidueKernel_integrable_line {σ : ℝ} (hσ : σ ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun y : ℝ => unitResidueKernel N ((σ : ℂ) + (y : ℂ) * I)) :=
  integrable_line_of_integrable_perronLine (unitResidueKernel_integrable hσ hN)

theorem differentiableOn_unitResidueKernel {N : ℕ} (hN : 1 ≤ N) (S : Set ℂ) :
    DifferentiableOn ℂ (unitResidueKernel N) (S \ {0}) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have heN : ((Real.exp 1 * N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.exp 1 * (N : ℝ) ≠ 0)
  unfold unitResidueKernel
  have h1 : DifferentiableOn ℂ (fun w : ℂ => ((Real.exp 1 * N : ℝ) : ℂ) ^ w / w ^ 2) (S \ {0}) :=
    ((differentiable_id (𝕜 := ℂ)).const_cpow (Or.inl heN)).differentiableOn.div
      ((differentiable_id (𝕜 := ℂ)).pow 2).differentiableOn (fun w hw => pow_ne_zero _ hw.2)
  have h2 : DifferentiableOn ℂ (fun w : ℂ => (N : ℂ) ^ w / w ^ 2) (S \ {0}) :=
    ((differentiable_id (𝕜 := ℂ)).const_cpow (Or.inl hN0)).differentiableOn.div
      ((differentiable_id (𝕜 := ℂ)).pow 2).differentiableOn (fun w hw => pow_ne_zero _ hw.2)
  exact h1.sub h2

theorem norm_unitResidueKernel_le {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) {w : ℂ}
    (hw : w.re ≤ b) {T : ℝ} (hT : 1 ≤ T) (him : |w.im| = T) :
    ‖unitResidueKernel N w‖ ≤ 2 * (Real.exp 1 * N) ^ b / T ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have heN1 : (1 : ℝ) ≤ Real.exp 1 * N := by nlinarith
  have hnorm : T ≤ ‖w‖ := him ▸ Complex.abs_im_le_norm w
  have hT0 : 0 < T := by linarith
  have hpos : (0 : ℝ) < Real.exp 1 * N := by positivity
  unfold unitResidueKernel
  have h1 : ‖((Real.exp 1 * N : ℝ) : ℂ) ^ w / w ^ 2‖ ≤ (Real.exp 1 * N) ^ b / T ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le heN1 hw) (by positivity)
      (pow_le_pow_left₀ hT0.le hnorm 2)
  have h2 : ‖(N : ℂ) ^ w / w ^ 2‖ ≤ (Real.exp 1 * N) ^ b / T ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_natCast_cpow_of_pos (by omega)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hT0.le hnorm 2)
    calc (N : ℝ) ^ w.re ≤ (N : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hN1 hw
      _ ≤ (Real.exp 1 * N) ^ b := Real.rpow_le_rpow (by positivity) (by nlinarith) hb
  calc ‖((Real.exp 1 * N : ℝ) : ℂ) ^ w / w ^ 2 - (N : ℂ) ^ w / w ^ 2‖
      ≤ ‖((Real.exp 1 * N : ℝ) : ℂ) ^ w / w ^ 2‖ + ‖(N : ℂ) ^ w / w ^ 2‖ := norm_sub_le _ _
    _ ≤ (Real.exp 1 * N) ^ b / T ^ 2 + (Real.exp 1 * N) ^ b / T ^ 2 := add_le_add h1 h2
    _ = 2 * (Real.exp 1 * N) ^ b / T ^ 2 := by ring

/-! ## Removable singularities and slope bounds -/

theorem differentiableAt_update_limUnder_of_bdd {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (Metric.ball c r \ {c}))
    (hb : ∀ w, dist w c < r → w ≠ c → ‖f w‖ ≤ M) :
    DifferentiableAt ℂ (Function.update f c (limUnder (𝓝[≠] c) f)) c := by
  have hupd : DifferentiableOn ℂ (Function.update f c (limUnder (𝓝[≠] c) f))
      (Metric.ball c r) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds _ hr) hd
      ⟨M, ?_⟩
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    exact hb z (Metric.mem_ball.mp hz) hz1
  exact hupd.differentiableAt (Metric.ball_mem_nhds _ hr)

theorem differentiableAt_update_of_tendsto {f : ℂ → ℂ} {c L : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (Metric.ball c r \ {c})) (hL : Tendsto f (𝓝[≠] c) (𝓝 L)) :
    DifferentiableAt ℂ (Function.update f c L) c := by
  have hev : ∀ᶠ z in 𝓝 c, z ∈ ({c}ᶜ : Set ℂ) → ‖f z‖ ≤ ‖L‖ + 1 := by
    have := hL.eventually (Metric.closedBall_mem_nhds L one_pos)
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with z hz hz1
    have h := hz hz1
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (f z) L]
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = min r r₁ := ⟨_, rfl⟩
  have hr'pos : 0 < r' := hr' ▸ lt_min hr hr₁
  rw [← hL.limUnder_eq]
  refine differentiableAt_update_limUnder_of_bdd hr'pos
    (hd.mono (diff_subset_diff_left (Metric.ball_subset_ball (hr' ▸ min_le_left _ _))))
    fun w hw hwc => hball (lt_of_lt_of_le hw (hr' ▸ min_le_right _ _)) hwc

theorem exists_bound_slope_of_differentiableAt {f : ℂ → ℂ} {c : ℂ}
    (hf : DifferentiableAt ℂ f c) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ w, dist w c < r → w ≠ c → ‖(f w - f c) / (w - c)‖ ≤ M := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have h2 := h.eventually (Metric.closedBall_mem_nhds (deriv f c) one_pos)
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h2
  refine ⟨r, hr, ‖deriv f c‖ + 1, fun w hw hwc => ?_⟩
  have h3 := hball hw hwc
  rw [slope_def_field, dist_eq_norm] at h3
  linarith [norm_sub_norm_le ((f w - f c) / (w - c)) (deriv f c)]

/-! ## `1/ζ(1+w) = w + O(w²)` and `e^w − 1 = w + O(w²)` -/

theorem tendsto_zetaInvClean_div_zero :
    Tendsto (fun w : ℂ => zetaInvClean (1 + w) / w) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto (fun w : ℂ => 1 + w) (𝓝[≠] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => 1 + w) (𝓝 0) (𝓝 (1 + 0)) :=
        (continuous_const.add continuous_id).tendsto (0 : ℂ)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun h => hw (by simpa using h)
  have h2 := (riemannZeta_residue_one.comp h1).inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw1 : 1 + w ≠ 1 := fun h => hw (by simpa using h)
  simp only [Function.comp]
  rw [zetaInvClean_of_ne hw1, add_sub_cancel_left, mul_inv, div_eq_mul_inv, mul_comm]

theorem differentiableAt_zetaInvClean_div (hRH : RiemannHypothesis) :
    DifferentiableAt ℂ (Function.update (fun w : ℂ => zetaInvClean (1 + w) / w) 0 1) 0 := by
  refine differentiableAt_update_of_tendsto (r := 1 / 4) (by norm_num) ?_
    tendsto_zetaInvClean_div_zero
  refine ((differentiableOn_zetaInvClean hRH).comp
    ((differentiable_id (𝕜 := ℂ)).const_add 1).differentiableOn ?_).div
    (differentiable_id (𝕜 := ℂ)).differentiableOn (fun w hw => hw.2)
  intro w hw
  show 1 / 2 < (1 + w).re
  rw [Complex.add_re, Complex.one_re]
  have h1 := (abs_le.mp (Complex.abs_re_le_norm w)).1
  have h2 : ‖w‖ < 1 / 4 := by
    have := hw.1
    rwa [Metric.mem_ball, dist_zero_right] at this
  linarith

theorem differentiableAt_expm1_div :
    DifferentiableAt ℂ (Function.update (fun w : ℂ => (Complex.exp w - 1) / w) 0 1) 0 := by
  refine differentiableAt_update_of_tendsto (r := 1) one_pos ?_ ?_
  · exact (Complex.differentiable_exp.sub_const 1).differentiableOn.div
      (differentiable_id (𝕜 := ℂ)).differentiableOn (fun w hw => hw.2)
  · have h := hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_exp 0)
    rw [Complex.exp_zero] at h
    refine h.congr' (Filter.Eventually.of_forall fun w => ?_)
    rw [slope_def_field, Complex.exp_zero, sub_zero]

theorem perronIntegrand_sub_kernel {N : ℕ} {w : ℂ} (hw : w ≠ 0) :
    perronIntegrand 1 N 1 w - unitResidueKernel N w =
      (N : ℂ) ^ w * ((zetaInvClean (1 + w) / w - 1) / w - ((Complex.exp w - 1) / w - 1) / w) := by
  have heN : ((Real.exp 1 * N : ℝ) : ℂ) ^ w = Complex.exp w * (N : ℂ) ^ w := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos 1).ne'),
      ← Complex.ofReal_log (Real.exp_pos 1).le, Real.log_exp, Complex.ofReal_one, one_mul]
  unfold perronIntegrand unitResidueKernel
  rw [heN]
  field_simp
  ring

theorem exists_bound_perronIntegrand_sub_kernel (hRH : RiemannHypothesis) {N : ℕ}
    (hN : 1 ≤ N) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ w : ℂ, dist w 0 < r → w ≠ 0 →
      ‖perronIntegrand 1 N 1 w - unitResidueKernel N w‖ ≤ M := by
  obtain ⟨r₁, hr₁, M₁, hM₁⟩ :=
    exists_bound_slope_of_differentiableAt (differentiableAt_zetaInvClean_div hRH)
  obtain ⟨r₂, hr₂, M₂, hM₂⟩ := exists_bound_slope_of_differentiableAt differentiableAt_expm1_div
  refine ⟨min (min r₁ r₂) 1, by positivity, N * (M₁ + M₂), fun w hw hw0 => ?_⟩
  have hw1 : dist w 0 < r₁ := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
  have hw2 : dist w 0 < r₂ := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
  have hw3 : dist w 0 < 1 := lt_of_lt_of_le hw (min_le_right _ _)
  have h1 := hM₁ w hw1 hw0
  have h2 := hM₂ w hw2 hw0
  rw [Function.update_of_ne hw0, Function.update_self, sub_zero] at h1
  rw [Function.update_of_ne hw0, Function.update_self, sub_zero] at h2
  rw [perronIntegrand_sub_kernel hw0, norm_mul]
  have hNw : ‖(N : ℂ) ^ w‖ ≤ N := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    have : w.re ≤ 1 := by
      rw [dist_zero_right] at hw3
      linarith [(abs_le.mp (Complex.abs_re_le_norm w)).2]
    calc (N : ℝ) ^ w.re ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) this
      _ = N := Real.rpow_one _
  exact mul_le_mul hNw ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
    (by positivity)

/-! ## The shift across the origin -/

theorem moebius_perron_shift_across_zero (hRH : RiemannHypothesis) {δ η : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) (hη : 0 < η) (hη' : η ≤ 1 / 2 - 2 * δ) {N : ℕ} (hN : 1 ≤ N) :
    ∫ t : ℝ, perronIntegrand 1 N 1 (perronLine δ t) =
      (∫ t : ℝ, perronIntegrand 1 N 1 (perronLine (-η) t)) + 1 := by
  have hlo : 1 / 2 + 2 * δ ≤ (1 : ℂ).re + (-η) := by rw [Complex.one_re]; linarith
  have hhi : (1 : ℂ).re + δ ≤ 2 := by rw [Complex.one_re]; linarith
  have hab : -η ≤ δ := by linarith
  have hη0 : -η ≠ 0 := neg_ne_zero.mpr hη.ne'
  obtain ⟨D, hD⟩ : ∃ D : ℂ → ℂ,
      D = fun w => perronIntegrand 1 N 1 w - unitResidueKernel N w := ⟨_, rfl⟩
  obtain ⟨r, hr, M, hM⟩ := exists_bound_perronIntegrand_sub_kernel hRH hN
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = min r (1 / 4) := ⟨_, rfl⟩
  have hr'pos : 0 < r' := hr' ▸ lt_min hr (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = Function.update D 0 (limUnder (𝓝[≠] 0) D) := ⟨_, rfl⟩
  have hGD : ∀ w, w ≠ 0 → G w = D w := fun w hw => by rw [hG, Function.update_of_ne hw]
  have hDdiff : DifferentiableOn ℂ D ({w : ℂ | -η ≤ w.re ∧ w.re ≤ δ} \ {0}) := by
    rw [hD]
    exact (differentiableOn_perronIntegrand hRH (a := -η) (b := δ) (s := 1)
      (by rw [Complex.one_re]; linarith) hN 1).sub (differentiableOn_unitResidueKernel hN _)
  have hDdiff' : DifferentiableOn ℂ D (Metric.ball 0 r' \ {0}) := by
    rw [hD]
    refine ((differentiableOn_perronIntegrand hRH (a := -1 / 4) (b := 1 / 4) (s := 1)
      (by rw [Complex.one_re]; norm_num) hN 1).mono ?_).sub
      (differentiableOn_unitResidueKernel hN _)
    intro w hw
    refine ⟨?_, hw.2⟩
    have h1 : ‖w‖ < 1 / 4 := by
      have := hw.1
      rw [Metric.mem_ball, dist_zero_right] at this
      exact lt_of_lt_of_le this (hr' ▸ min_le_right _ _)
    have h2 := abs_le.mp (Complex.abs_re_le_norm w)
    constructor <;> linarith [h2.1, h2.2]
  have hG0 : DifferentiableAt ℂ G 0 := by
    rw [hG]
    exact differentiableAt_update_limUnder_of_bdd (M := M) hr'pos hDdiff'
      (fun w hw hw0 => by rw [hD]; exact hM w (lt_of_lt_of_le hw (hr' ▸ min_le_left _ _)) hw0)
  have hGdiff : DifferentiableOn ℂ G {w : ℂ | -η ≤ w.re ∧ w.re ≤ δ} := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      exact hG0.differentiableWithinAt
    · have h1 : DifferentiableWithinAt ℂ D {w : ℂ | -η ≤ w.re ∧ w.re ≤ δ} w :=
        (differentiableWithinAt_inter ((isOpen_ne (x := (0 : ℂ))).mem_nhds hw0)).mp
          (hDdiff w ⟨hw, hw0⟩)
      refine h1.congr_of_eventuallyEq ?_ (hGD w hw0)
      exact eventually_nhdsWithin_of_eventually_nhds
        (((isOpen_ne (x := (0 : ℂ))).eventually_mem hw0).mono fun z hz => hGD z hz)
  have hGint : ∀ σ : ℝ, σ ≠ 0 → -η ≤ σ → σ ≤ δ →
      Integrable (fun y : ℝ => G ((σ : ℂ) + (y : ℂ) * I)) := by
    intro σ hσ hσ1 hσ2
    have hne : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * I ≠ 0 := fun y h =>
      hσ (by simpa using congrArg Complex.re h)
    refine ((integrable_perronIntegrand_line hRH hδ hδ' hlo hhi hN le_rfl hσ hσ1 hσ2).sub
      (unitResidueKernel_integrable_line hσ hN)).congr (Filter.Eventually.of_forall fun y => ?_)
    show perronIntegrand 1 N 1 _ - unitResidueKernel N _ = G _
    rw [hGD _ (hne y), hD]
  obtain ⟨g, hg, hdecay⟩ := perronIntegrand_decay hRH hδ hδ' hlo hhi hN (k := 1) le_rfl
  have hgk : Tendsto (fun T : ℝ => 2 * (Real.exp 1 * N) ^ δ / T ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (2 * (Real.exp 1 * N) ^ δ)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    refine this.congr fun T => ?_
    rw [div_eq_mul_inv, inv_pow]
  have hdec : ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-η) δ,
      ‖G (x + T * I)‖ ≤ g T + 2 * (Real.exp 1 * N) ^ δ / T ^ 2 ∧
      ‖G (x + (-T : ℝ) * I)‖ ≤ g T + 2 * (Real.exp 1 * N) ^ δ / T ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    intro x hx
    have hT0 : 0 ≤ T := by linarith
    have hne1 : (x : ℂ) + (T : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    have hne2 : (x : ℂ) + ((-T : ℝ) : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    obtain ⟨hd1, hd2⟩ := hdecay T x hT hx
    constructor
    · rw [hGD _ hne1, hD]
      refine (norm_sub_le _ _).trans (add_le_add hd1 (norm_unitResidueKernel_le hN hδ.le ?_ hT ?_))
      · simp [hx.2]
      · simp [abs_of_nonneg hT0]
    · rw [hGD _ hne2, hD]
      refine (norm_sub_le _ _).trans (add_le_add hd2 (norm_unitResidueKernel_le hN hδ.le ?_ hT ?_))
      · simp [hx.2]
      · simp [abs_of_nonneg hT0]
  have hshift := vertical_line_integral_shift hab hGdiff (hGint (-η) hη0 le_rfl hab)
    (hGint δ hδ.ne' hab le_rfl) (by simpa using hg.add hgk) hdec
  have hL : ∀ σ : ℝ, σ ≠ 0 → -η ≤ σ → σ ≤ δ → ∫ t : ℝ, G (perronLine σ t) =
      (∫ t : ℝ, perronIntegrand 1 N 1 (perronLine σ t)) -
        ∫ t : ℝ, unitResidueKernel N (perronLine σ t) := by
    intro σ hσ hσ1 hσ2
    rw [← integral_sub (integrable_perronLine_of_integrable_line
      (integrable_perronIntegrand_line hRH hδ hδ' hlo hhi hN le_rfl hσ hσ1 hσ2))
      (unitResidueKernel_integrable hσ hN)]
    congr 1
    funext t
    rw [hGD _ (perronLine_ne_zero' hσ t), hD]
  have key : ∫ t : ℝ, G (perronLine (-η) t) = ∫ t : ℝ, G (perronLine δ t) := by
    rw [integral_perronLine_eq, integral_perronLine_eq, hshift]
  rw [hL (-η) hη0 le_rfl hab, hL δ hδ.ne' hab le_rfl,
    unitResidueKernel_integral_neg (neg_lt_zero.mpr hη) hN, unitResidueKernel_integral_pos hδ hN]
    at key
  linear_combination -key

/-- The shifted integral is `O(N^{-η})`, uniformly in `N`. -/
theorem norm_integral_perronIntegrand_neg_le (hRH : RiemannHypothesis) {δ η : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) (hη : 0 < η) (hη' : η ≤ 1 / 2 - 2 * δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
      ‖∫ t : ℝ, perronIntegrand 1 N 1 (perronLine (-η) t)‖ ≤ B * (N : ℝ) ^ (-η) := by
  have hlo : 1 / 2 + 2 * δ ≤ (1 : ℂ).re + (-η) := by rw [Complex.one_re]; linarith
  have hhi : (1 : ℂ).re + δ ≤ 2 := by rw [Complex.one_re]; linarith
  have hη0 : -η ≠ 0 := neg_ne_zero.mpr hη.ne'
  obtain ⟨C, hC, hb⟩ := norm_perronIntegrand_le hRH hδ hδ' hlo hhi 1
  have hbint := integrable_polynomial_div_perronLine_pow' hη0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) ≤ 4) (k := 1) (by norm_num)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨C * (2 * Real.pi) ^ (1 / 2 : ℝ) *
    ∫ t : ℝ, (|t| + 4) ^ (1 / 2 : ℝ) / ‖perronLine (-η) t‖ ^ (1 + 1), ?_, fun N hN => ?_⟩
  · refine mul_nonneg (by positivity) (integral_nonneg fun t => ?_)
    positivity
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ t : ℝ, ‖perronIntegrand 1 N 1 (perronLine (-η) t)‖ ≤
      (C * (2 * Real.pi) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-η)) *
        ((|t| + 4) ^ (1 / 2 : ℝ) / ‖perronLine (-η) t‖ ^ (1 + 1)) := by
    intro t
    have h := hb N hN (perronLine (-η) t) (by rw [perronLine_re]) (by rw [perronLine_re]; linarith)
    rw [perronLine_re, perronLine_im] at h
    simp only [Complex.one_im, abs_zero, zero_add] at h
    refine h.trans ?_
    have hkey : (|2 * Real.pi * t| + 4) ^ (1 / 2 : ℝ) ≤
        (2 * Real.pi) ^ (1 / 2 : ℝ) * (|t| + 4) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow hpi.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [abs_mul, abs_of_pos hpi]
      nlinarith [Real.two_le_pi]
    calc C * (|2 * Real.pi * t| + 4) ^ (1 / 2 : ℝ) *
          ((N : ℝ) ^ (-η) / ‖perronLine (-η) t‖ ^ (1 + 1))
        ≤ C * ((2 * Real.pi) ^ (1 / 2 : ℝ) * (|t| + 4) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ (-η) / ‖perronLine (-η) t‖ ^ (1 + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hC.le) (by positivity)
      _ = _ := by ring
  calc ∫ t : ℝ, ‖perronIntegrand 1 N 1 (perronLine (-η) t)‖
      ≤ ∫ t : ℝ, (C * (2 * Real.pi) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-η)) *
          ((|t| + 4) ^ (1 / 2 : ℝ) / ‖perronLine (-η) t‖ ^ (1 + 1)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
          (hbint.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = _ := by rw [integral_const_mul]; ring

/-! ## The smoothed Möbius mean -/

/-- The smoothed Möbius Dirichlet polynomial `Σ_{n≤N} μ(n)(1 − log n/log N) n^{-s}`. -/
noncomputable def moebiusSmoothedSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, moebiusC n * ((1 - Real.log n / Real.log N : ℝ) : ℂ) * (n : ℂ) ^ (-s)

theorem log_mul_moebiusSmoothedSum_one_eq (hRH : RiemannHypothesis) {δ η : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 8) (hη : 0 < η) (hη' : η ≤ 1 / 2 - 2 * δ) {N : ℕ} (hN : 2 ≤ N) :
    ((Real.log N : ℝ) : ℂ) * moebiusSmoothedSum N 1 =
      (∫ t : ℝ, perronIntegrand 1 N 1 (perronLine (-η) t)) + 1 := by
  rw [← moebius_perron_shift_across_zero hRH hδ hδ' hη hη' (by omega)]
  unfold moebiusSmoothedSum
  rw [perron_smoothed_moebius hδ (by rw [Complex.one_re]; linarith) hN]
  congr 1
  funext t
  unfold perronIntegrand
  rw [zetaInvClean_of_ne]
  intro h
  have := congrArg Complex.re h
  rw [Complex.add_re, Complex.one_re, perronLine_re] at this
  simp at this
  linarith

/-- Under RH, `log N · Σ_{n≤N} μ(n)(1 − log n/log N)/n = 1 + O(N^{-η})`. -/
theorem norm_log_mul_moebiusSmoothedSum_one_sub_one_le (hRH : RiemannHypothesis) :
    ∃ B η : ℝ, 0 ≤ B ∧ 0 < η ∧ ∀ N : ℕ, 2 ≤ N →
      ‖((Real.log N : ℝ) : ℂ) * moebiusSmoothedSum N 1 - 1‖ ≤ B * (N : ℝ) ^ (-η) := by
  obtain ⟨B, hB, hbound⟩ := norm_integral_perronIntegrand_neg_le hRH (δ := 1 / 16) (η := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B, 1 / 4, hB, by norm_num, fun N hN => ?_⟩
  rw [log_mul_moebiusSmoothedSum_one_eq hRH (δ := 1 / 16) (η := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hN, add_sub_cancel_right]
  exact hbound N (by omega)

theorem tendsto_log_mul_moebiusSmoothedSum_one (hRH : RiemannHypothesis) :
    Tendsto (fun N : ℕ => ((Real.log N : ℝ) : ℂ) * moebiusSmoothedSum N 1) atTop (𝓝 1) := by
  obtain ⟨B, η, hB, hη, hbound⟩ := norm_log_mul_moebiusSmoothedSum_one_sub_one_le hRH
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => B * (N : ℝ) ^ (-η)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul B
    simpa using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact hbound N hN

/-- Under RH the smoothed Möbius mean `Σ_{n≤N} μ(n)(1 − log n/log N)/n` tends to `0`. -/
theorem tendsto_moebiusSmoothedSum_one (hRH : RiemannHypothesis) :
    Tendsto (fun N : ℕ => moebiusSmoothedSum N 1) atTop (𝓝 0) := by
  have h1 := tendsto_log_mul_moebiusSmoothedSum_one hRH
  have h2 : Tendsto (fun N : ℕ => (((Real.log N)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h' := (Complex.continuous_ofReal.tendsto 0).comp h
    rw [Complex.ofReal_zero] at h'
    exact h'
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog : ((Real.log N : ℝ) : ℂ) ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    exact_mod_cast (Real.log_pos this).ne'
  rw [Complex.ofReal_inv, mul_comm ((Real.log N : ℝ) : ℂ) (moebiusSmoothedSum N 1),
    mul_inv_cancel_right₀ hlog]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.perron_kernel_integral_neg
#print axioms CompactDualSpectrum.moebius_perron_shift_across_zero
#print axioms CompactDualSpectrum.tendsto_log_mul_moebiusSmoothedSum_one
#print axioms CompactDualSpectrum.tendsto_moebiusSmoothedSum_one
