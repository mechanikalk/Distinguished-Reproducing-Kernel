import MoebiusMeanValue
import BaezDuarteApproximant

/-! Reduction of the Báez-Duarte estimate to a critical-line estimate.

Mellin–Plancherel turns `‖1 − f_N‖²` into `∫ |Mellin(1 − f_N)(1/2 + 2πit)|² dt`,
and `Mellin(1 − f_N)(s) = (1 − ζ(s)(M_N(s) − M_N(1)))/s` where
`M_N(s) = Σ_{n≤N} μ(n)(1 − log n/log N) n^{-s}`. Splitting off the term
`M_N(1) ζ(s)/s` and using that `ζ(s)/s = 1/(s−1) − Mellin({1/x})` is square
integrable on the line (Plancherel again, for the bounded section `{1/x}`),
the estimate reduces to two statements:

* `M_N(1) → 0`, which `MoebiusMeanValue` proves under RH
  (`tendsto_moebiusSmoothedSum_one`);
* the line estimate `∫ |1 − ζ(s_t) M_N(s_t)|²/|s_t|² dt → 0`
  (`BaezDuarteLineEstimate`), the genuinely analytic input, which needs a
  mean-square bound for `ζ(s)M_N(s) − 1` on the critical line and is not
  proved here.

`baezDuarteEstimate_of_rh_of_line` assembles the reduction. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform InnerProductSpace

/-- The critical-line parametrisation `s_t = 1/2 + 2πit` used by Mellin–Plancherel. -/
def criticalLine (t : ℝ) : ℂ := 1 / 2 + 2 * Real.pi * t * Complex.I

theorem criticalLine_re (t : ℝ) : (criticalLine t).re = 1 / 2 := by simp [criticalLine]

theorem criticalLine_im (t : ℝ) : (criticalLine t).im = 2 * Real.pi * t := by simp [criticalLine]

theorem criticalLine_ne_zero (t : ℝ) : criticalLine t ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [criticalLine_re, Complex.zero_re] at this
  norm_num at this

theorem criticalLine_ne_one (t : ℝ) : criticalLine t ≠ 1 := fun h => by
  have := congrArg Complex.re h
  rw [criticalLine_re, Complex.one_re] at this
  norm_num at this

theorem criticalLine_continuous : Continuous criticalLine := by
  unfold criticalLine
  fun_prop

/-! ## The defect section `1 − f_N` -/

/-- The defect `1 − f_N` on `(0,1)`, extended by zero. -/
def baezDuarteDefect (N : ℕ) (x : ℝ) : ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x - baezDuarteApproximant N x

theorem baezDuarteApproximant_measurable (N : ℕ) : Measurable (baezDuarteApproximant N) := by
  unfold baezDuarteApproximant
  exact Finset.measurable_sum _ fun n _ => nymanBeurling_measurable.const_smul (baezDuarteWeight N n)

theorem baezDuarteApproximant_norm_le (N : ℕ) (x : ℝ) :
    ‖baezDuarteApproximant N x‖ ≤ ∑ n ∈ Finset.Icc 2 N, 3 * ‖baezDuarteWeight N n‖ := by
  unfold baezDuarteApproximant
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (nymanBeurling_norm_le (natScale n (Finset.mem_Icc.mp hn).1).2 x) (norm_nonneg _)

theorem nymanBeurling_natScale_eq_zero {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    nymanBeurling (1 / n) x = 0 :=
  nymanBeurling_eq_zero (natScale n hn).2 hx

theorem baezDuarteApproximant_eq_zero (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    baezDuarteApproximant N x = 0 := by
  unfold baezDuarteApproximant
  exact Finset.sum_eq_zero fun n hn => by
    rw [nymanBeurling_natScale_eq_zero (Finset.mem_Icc.mp hn).1 hx, smul_zero]

theorem baezDuarteApproximant_memLp (N : ℕ) :
    MemLp (baezDuarteApproximant N) 2 unitScaleMeasure :=
  MemLp.of_bound (baezDuarteApproximant_measurable N).aestronglyMeasurable _
    (ae_of_all _ (baezDuarteApproximant_norm_le N))

theorem norm_indicator_unit_le (x : ℝ) :
    ‖(Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx]; simp
  · rw [indicator_of_notMem hx]; simp

theorem baezDuarteDefect_measurable (N : ℕ) : Measurable (baezDuarteDefect N) :=
  (measurable_const.indicator measurableSet_Ioo).sub (baezDuarteApproximant_measurable N)

theorem baezDuarteDefect_norm_le (N : ℕ) (x : ℝ) :
    ‖baezDuarteDefect N x‖ ≤ 1 + ∑ n ∈ Finset.Icc 2 N, 3 * ‖baezDuarteWeight N n‖ := by
  unfold baezDuarteDefect
  refine (norm_sub_le _ _).trans (add_le_add ?_ (baezDuarteApproximant_norm_le N x))
  exact norm_indicator_unit_le x

theorem baezDuarteDefect_eq_zero (N : ℕ) {x : ℝ} (hx : 1 ≤ x) : baezDuarteDefect N x = 0 := by
  unfold baezDuarteDefect
  rw [indicator_of_notMem (fun h => by linarith [h.2]), baezDuarteApproximant_eq_zero N hx, sub_zero]

theorem baezDuarteDefect_memLp (N : ℕ) : MemLp (baezDuarteDefect N) 2 unitScaleMeasure :=
  MemLp.of_bound (baezDuarteDefect_measurable N).aestronglyMeasurable _
    (ae_of_all _ (baezDuarteDefect_norm_le N))

/-! ## Mellin transform of the defect -/

theorem mellinConvergent_indicator_unit {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent ((Ioo (0 : ℝ) 1).indicator fun _ => (1 : ℂ)) s :=
  mellinConvergent_of_bounded_of_vanish (measurable_const.indicator measurableSet_Ioo) (C := 1)
    norm_indicator_unit_le
    (fun _ hx => indicator_of_notMem (fun h => by linarith [h.2]) _) hs

theorem mellinConvergent_baezDuarteApproximant (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (baezDuarteApproximant N) s :=
  mellinConvergent_of_bounded_of_vanish (baezDuarteApproximant_measurable N)
    (baezDuarteApproximant_norm_le N) (fun _ hx => baezDuarteApproximant_eq_zero N hx) hs

theorem sum_baezDuarteWeight_cpow (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    ∑ n ∈ Finset.Icc 2 N, baezDuarteWeight N n * (n : ℂ) ^ (-s) = 1 - moebiusSmoothedSum N s := by
  unfold moebiusSmoothedSum
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 : moebiusC 1 * ((1 - Real.log (1 : ℕ) / Real.log N : ℝ) : ℂ) * ((1 : ℕ) : ℂ) ^ (-s) = 1 := by
    simp [moebiusC]
  rw [h1]
  have h2 : ∀ n ∈ Finset.Icc 2 N, baezDuarteWeight N n * (n : ℂ) ^ (-s) =
      -(moebiusC n * ((1 - Real.log n / Real.log N : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
    intro n _
    unfold baezDuarteWeight moebiusC
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib]
  ring

theorem sum_baezDuarteWeight_inv (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, baezDuarteWeight N n * (n : ℂ)⁻¹ = 1 - moebiusSmoothedSum N 1 := by
  rw [← sum_baezDuarteWeight_cpow N hN 1]
  exact Finset.sum_congr rfl fun n _ => by rw [Complex.cpow_neg_one]

/-- `Mellin(1 − f_N)(s) = (1 − ζ(s)(M_N(s) − M_N(1)))/s`. -/
theorem mellin_baezDuarteDefect (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin (baezDuarteDefect N) s =
      (1 - riemannZeta s * (moebiusSmoothedSum N s - moebiusSmoothedSum N 1)) / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  unfold baezDuarteDefect
  rw [(hasMellin_sub (mellinConvergent_indicator_unit hs)
    (mellinConvergent_baezDuarteApproximant N hs)).2, mellin_constant_unit hs,
    mellin_baezDuarteApproximant N hs hs1, sum_baezDuarteWeight_cpow N hN s,
    sum_baezDuarteWeight_inv N hN]
  field_simp
  ring

/-! ## Plancherel on the critical line -/

theorem memLp_mellin_criticalLine {f : ℝ → ℂ} (hf : Measurable f)
    (hf2 : MemLp f 2 unitScaleMeasure) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hfv : ∀ x, 1 ≤ x → f x = 0) :
    MemLp (fun t : ℝ => mellin f (criticalLine t)) 2 volume := by
  have h1 := fourier_toLp_eq_of_integrable (logScaleLift_integrable hf hC) (logScaleLift_memLp hf hf2)
  refine (Lp.memLp _).ae_eq (h1.trans (Filter.Eventually.of_forall fun t => ?_))
  exact fourier_logScaleLift_eq_mellin f hfv t

theorem integral_sq_norm_eq_integral_sq_norm_mellin {f : ℝ → ℂ} (hf : Measurable f)
    (hf2 : MemLp f 2 unitScaleMeasure) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hfv : ∀ x, 1 ≤ x → f x = 0) :
    ∫ x, ‖f x‖ ^ 2 ∂unitScaleMeasure = ∫ t : ℝ, ‖mellin f (criticalLine t)‖ ^ 2 := by
  have h := mellinPlancherel_inner_of_bounded hf hf hf2 hf2 hC hC hfv hfv
  have hl : ⟪MemLp.toLp f hf2, MemLp.toLp f hf2⟫_ℂ =
      ((∫ x, ‖f x‖ ^ 2 ∂unitScaleMeasure : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf2] with x hx
    rw [hx, RCLike.inner_apply', RCLike.conj_mul, Complex.ofReal_pow]
    rfl
  have hr : (∫ t : ℝ, (starRingEnd ℂ) (mellin f (criticalLine t)) * mellin f (criticalLine t)) =
      ((∫ t : ℝ, ‖mellin f (criticalLine t)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext t
    rw [RCLike.conj_mul, Complex.ofReal_pow]
    rfl
  have := hl.symm.trans (h.trans hr)
  exact_mod_cast this

theorem memLp_one_div_criticalLine_sub_one :
    MemLp (fun t : ℝ => 1 / (criticalLine t - 1)) 2 volume := by
  have hcont : Continuous fun t : ℝ => 1 / (criticalLine t - 1) :=
    continuous_const.div (criticalLine_continuous.sub continuous_const)
      (fun t => sub_ne_zero.mpr (criticalLine_ne_one t))
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  refine (integrable_inv_one_add_sq.const_mul 4).mono' (hcont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_div, norm_one, div_pow, one_pow, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, criticalLine_re, criticalLine_im, Complex.one_re,
    Complex.one_im, sub_zero]
  have hpi := Real.two_le_pi
  have hB : (0 : ℝ) < (1 + t ^ 2) / 4 := by positivity
  calc 1 / ((1 / 2 - 1) * (1 / 2 - 1) + 2 * Real.pi * t * (2 * Real.pi * t))
      ≤ 1 / ((1 + t ^ 2) / 4) :=
        one_div_le_one_div_of_le hB (by
          nlinarith [mul_nonneg (sq_nonneg t) (by nlinarith [hpi] : (0 : ℝ) ≤ 4 * Real.pi ^ 2 - 1 / 4)])
    _ = 4 * (1 + t ^ 2)⁻¹ := by field_simp

/-- `ζ(s)/s` is square integrable on the critical line: it is
`1/(s−1) − Mellin({1/x})`, and `{1/x}` is a bounded section. -/
theorem memLp_zeta_div_criticalLine :
    MemLp (fun t : ℝ => riemannZeta (criticalLine t) / criticalLine t) 2 volume := by
  have h1 : MemLp (fun t : ℝ => mellin fractInv (criticalLine t)) 2 volume :=
    memLp_mellin_criticalLine fractInv_measurable
      (MemLp.of_bound fractInv_measurable.aestronglyMeasurable 1 (ae_of_all _ fractInv_norm_le))
      fractInv_norm_le (fun _ hx => fractInv_eq_zero_of_one_le hx)
  have h2 := memLp_one_div_criticalLine_sub_one
  have heq : (fun t : ℝ => riemannZeta (criticalLine t) / criticalLine t) =
      fun t => 1 / (criticalLine t - 1) - mellin fractInv (criticalLine t) := by
    funext t
    rw [mellin_fractInv, fractTailIntegral_eq_of_re_pos (by rw [criticalLine_re]; norm_num)
      (criticalLine_ne_one t)]
    ring
  rw [heq]
  exact h2.sub h1

/-! ## The reduction -/

/-- The critical-line estimate: `∫ |1 − ζ(s_t) M_N(s_t)|² / |s_t|² dt → 0`. This is the
analytic input of Báez-Duarte's theorem that remains open here. -/
def BaezDuarteLineEstimate : Prop :=
  Tendsto (fun N : ℕ => ∫ t : ℝ, ‖(1 - riemannZeta (criticalLine t) *
    moebiusSmoothedSum N (criticalLine t)) / criticalLine t‖ ^ 2) atTop (𝓝 0)

theorem baezDuarteEstimate_of_line
    (hM1 : Tendsto (fun N : ℕ => moebiusSmoothedSum N 1) atTop (𝓝 0))
    (hline : BaezDuarteLineEstimate) : BaezDuarteEstimate := by
  unfold BaezDuarteEstimate
  unfold BaezDuarteLineEstimate at hline
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = ∫ t : ℝ, ‖riemannZeta (criticalLine t) / criticalLine t‖ ^ 2 := ⟨_, rfl⟩
  have hZint : Integrable (fun t : ℝ => ‖riemannZeta (criticalLine t) / criticalLine t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm memLp_zeta_div_criticalLine.1).mp memLp_zeta_div_criticalLine
  have hdef : ∀ N : ℕ, ∫ x, ‖(1 : ℂ) - baezDuarteApproximant N x‖ ^ 2 ∂unitScaleMeasure =
      ∫ x, ‖baezDuarteDefect N x‖ ^ 2 ∂unitScaleMeasure := by
    intro N
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    unfold baezDuarteDefect
    rw [indicator_of_mem hx]
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ∫ x, ‖(1 : ℂ) - baezDuarteApproximant N x‖ ^ 2 ∂unitScaleMeasure ≤
        2 * (∫ t : ℝ, ‖(1 - riemannZeta (criticalLine t) *
          moebiusSmoothedSum N (criticalLine t)) / criticalLine t‖ ^ 2) +
        2 * ‖moebiusSmoothedSum N 1‖ ^ 2 * Z := by
    intro N hN
    rw [hdef N, integral_sq_norm_eq_integral_sq_norm_mellin (baezDuarteDefect_measurable N)
      (baezDuarteDefect_memLp N) (baezDuarteDefect_norm_le N)
      (fun _ hx => baezDuarteDefect_eq_zero N hx)]
    have hpt : ∀ t : ℝ, mellin (baezDuarteDefect N) (criticalLine t) =
        (1 - riemannZeta (criticalLine t) * moebiusSmoothedSum N (criticalLine t)) / criticalLine t +
          moebiusSmoothedSum N 1 * (riemannZeta (criticalLine t) / criticalLine t) := by
      intro t
      rw [mellin_baezDuarteDefect N hN (by rw [criticalLine_re]; norm_num) (criticalLine_ne_one t)]
      have := criticalLine_ne_zero t
      field_simp
      ring
    have hE : MemLp (fun t : ℝ => (1 - riemannZeta (criticalLine t) *
        moebiusSmoothedSum N (criticalLine t)) / criticalLine t) 2 volume := by
      have h := (memLp_mellin_criticalLine (baezDuarteDefect_measurable N) (baezDuarteDefect_memLp N)
        (baezDuarteDefect_norm_le N) (fun _ hx => baezDuarteDefect_eq_zero N hx)).sub
        (memLp_zeta_div_criticalLine.const_mul (moebiusSmoothedSum N 1))
      refine h.ae_eq (Filter.Eventually.of_forall fun t => ?_)
      show mellin (baezDuarteDefect N) (criticalLine t) -
        moebiusSmoothedSum N 1 * (riemannZeta (criticalLine t) / criticalLine t) = _
      rw [hpt t]
      ring
    have hEint := (memLp_two_iff_integrable_sq_norm hE.1).mp hE
    simp_rw [hpt]
    calc ∫ t : ℝ, ‖(1 - riemannZeta (criticalLine t) * moebiusSmoothedSum N (criticalLine t)) /
            criticalLine t + moebiusSmoothedSum N 1 * (riemannZeta (criticalLine t) /
            criticalLine t)‖ ^ 2
        ≤ ∫ t : ℝ, (2 * ‖(1 - riemannZeta (criticalLine t) * moebiusSmoothedSum N (criticalLine t)) /
            criticalLine t‖ ^ 2 + 2 * ‖moebiusSmoothedSum N 1‖ ^ 2 *
            ‖riemannZeta (criticalLine t) / criticalLine t‖ ^ 2) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
            ((hEint.const_mul 2).add (hZint.const_mul _)) (Filter.Eventually.of_forall fun t => ?_)
          have h1 := norm_add_le ((1 - riemannZeta (criticalLine t) *
            moebiusSmoothedSum N (criticalLine t)) / criticalLine t)
            (moebiusSmoothedSum N 1 * (riemannZeta (criticalLine t) / criticalLine t))
          rw [norm_mul] at h1
          have h0 := norm_nonneg ((1 - riemannZeta (criticalLine t) *
            moebiusSmoothedSum N (criticalLine t)) / criticalLine t)
          have h0' := norm_nonneg (moebiusSmoothedSum N 1 * (riemannZeta (criticalLine t) /
            criticalLine t))
          rw [norm_mul] at h0'
          have hn := norm_nonneg ((1 - riemannZeta (criticalLine t) *
            moebiusSmoothedSum N (criticalLine t)) / criticalLine t +
            moebiusSmoothedSum N 1 * (riemannZeta (criticalLine t) / criticalLine t))
          nlinarith [sq_nonneg (‖(1 - riemannZeta (criticalLine t) *
            moebiusSmoothedSum N (criticalLine t)) / criticalLine t‖ -
            ‖moebiusSmoothedSum N 1‖ * ‖riemannZeta (criticalLine t) / criticalLine t‖)]
      _ = _ := by
          rw [integral_add (hEint.const_mul 2) (hZint.const_mul _), integral_const_mul,
            integral_const_mul, hZ]
  have hlim : Tendsto (fun N : ℕ => 2 * (∫ t : ℝ, ‖(1 - riemannZeta (criticalLine t) *
      moebiusSmoothedSum N (criticalLine t)) / criticalLine t‖ ^ 2) +
      2 * ‖moebiusSmoothedSum N 1‖ ^ 2 * Z) atTop (𝓝 0) := by
    have h1 := hline.const_mul 2
    have h2 := ((hM1.norm.pow 2).const_mul 2).mul_const Z
    simpa using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => integral_nonneg fun x => by positivity)
    ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hbound N hN

/-- Under RH, the Báez-Duarte estimate follows from the critical-line estimate. -/
theorem baezDuarteEstimate_of_rh_of_line (hRH : RiemannHypothesis)
    (hline : BaezDuarteLineEstimate) : BaezDuarteEstimate :=
  baezDuarteEstimate_of_line (tendsto_moebiusSmoothedSum_one hRH) hline

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.mellin_baezDuarteDefect
#print axioms CompactDualSpectrum.memLp_zeta_div_criticalLine
#print axioms CompactDualSpectrum.baezDuarteEstimate_of_line
#print axioms CompactDualSpectrum.baezDuarteEstimate_of_rh_of_line
