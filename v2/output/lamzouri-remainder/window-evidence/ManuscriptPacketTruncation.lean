import ManuscriptSmoothWindow
import SplitWindowApproximation

open MeasureTheory Set Finset
noncomputable section
namespace CompactDualHeight

private def finiteShift (n : ℕ) (ω : PacketSample) : ℝ :=
  ∑ i ∈ range n, packetIncrement 1 i ω

private theorem finiteShift_measurable (n : ℕ) : Measurable (finiteShift n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_packetIncrement 1 i

private def finiteShiftLaw (n : ℕ) := (packetPathLaw 1).map (finiteShift n)

private instance (n : ℕ) : IsProbabilityMeasure (finiteShiftLaw n) :=
  Measure.isProbabilityMeasure_map (finiteShift_measurable n).aemeasurable

/-- Retain the first paired box as a density and the next n pairs as random shifts. -/
def finiteManuscriptPacket (n : ℕ) : ℝ → ℝ :=
  shiftAverage (finiteShiftLaw n) (pairedHead (boxWidth 0))

def finiteManuscriptWindow (n : ℕ) : ℝ → ℝ :=
  logPacketWindow (packetCorrelation (finiteManuscriptPacket n))

private theorem width0 : 0 < boxWidth 0 := by norm_num [boxWidth]

private theorem finitePacket_continuous (n : ℕ) : Continuous (finiteManuscriptPacket n) :=
  shiftAverage_continuous _ (pairedHead_continuous width0)
    (compact_of_support_interval (pairedHead_support width0))

private theorem finitePacket_support (n : ℕ) :
    Function.support (finiteManuscriptPacket n) ⊆ Icc (-(1/4)) (1/4) := by
  have hμ : ∀ᵐ t ∂finiteShiftLaw n, |t| ≤ 4*boxWidth 1 :=
    (ae_map_iff (finiteShift_measurable n).aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)).mpr
      (ae_of_all _ (packetPartialSum_bound 1 n))
  have h := shiftAverage_support (pairedHead_support width0) hμ
  norm_num [finiteManuscriptPacket, boxWidth] at h ⊢
  exact h

theorem pairedHead_lipschitz {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    |pairedHead h a - pairedHead h b| ≤
      (Real.cosh (2*h)/(4*(Real.sinh h)^2)) * |a-b| := by
  let u := fun z : ℝ ↦ max (2*h-|z|) 0
  have hu (z : ℝ) : u z ∈ Icc 0 (2*h) :=
    ⟨le_max_right _ _, max_le (by linarith [abs_nonneg z]) (by linarith)⟩
  have hd : |u a-u b| ≤ |a-b| := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [show 2*h-|a|-(2*h-|b|) = |b|-|a| by ring]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm b a)
  have hs := (convex_Icc (0:ℝ) (2*h)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (Real.hasDerivAt_sinh z).differentiableAt)
    (C := Real.cosh (2*h)) (fun z hz ↦ by
      rw [(Real.hasDerivAt_sinh z).deriv, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg hz.1, abs_of_pos (by linarith : 0 < 2*h)]
      exact hz.2)
    (hu b) (hu a)
  simp only [Real.norm_eq_abs] at hs
  rw [pairedHead_eq hh, pairedHead_eq hh, ← sub_div, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ 4*(Real.sinh h)^2)]
  calc
    _ ≤ (Real.cosh (2*h)*|a-b|)/(4*(Real.sinh h)^2) :=
      div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hd (Real.cosh_pos _).le))
        (by positivity)
    _ = _ := by ring

private theorem shift_integrable (u : ℝ) {S : PacketSample → ℝ} (hS : Measurable S)
    {M : ℝ} (hM : ∀ t, |pairedHead (boxWidth 0) t| ≤ M) :
    Integrable (fun ω ↦ pairedHead (boxWidth 0) (u-S ω)) (packetPathLaw 1) :=
  Integrable.of_bound ((pairedHead_continuous width0).measurable.comp
    (measurable_const.sub hS)).aestronglyMeasurable M (ae_of_all _ fun ω ↦ hM (u-S ω))

/-- The first omitted shift has geometric scale. The estimate is uniform
in the log coordinate and comes from a coupling on the original product space. -/
theorem manuscriptPacket_finite_error : ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (u : ℝ),
    |manuscriptPacket u - finiteManuscriptPacket n u| ≤ L/(2:ℝ)^n := by
  let h := boxWidth 0
  let K := Real.cosh (2*h)/(4*(Real.sinh h)^2)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨M,hM⟩ := (compact_of_support_interval (pairedHead_support width0)).exists_bound_of_continuous
    (pairedHead_continuous width0)
  refine ⟨K/8, by positivity, fun n u ↦ ?_⟩
  let f := fun t : ℝ ↦ pairedHead h (u-t)
  have hc : Continuous f := (pairedHead_continuous width0).comp (continuous_const.sub continuous_id)
  change |(∫ t, f t ∂(packetPathLaw 1).map (packetTailSum 1)) -
    ∫ t, f t ∂(packetPathLaw 1).map (finiteShift n)| ≤ _
  rw [integral_map (measurable_packetTailSum 1).aemeasurable hc.aestronglyMeasurable,
    integral_map (finiteShift_measurable n).aemeasurable hc.aestronglyMeasurable,
    ← integral_sub (shift_integrable u (measurable_packetTailSum 1) hM)
      (shift_integrable u (finiteShift_measurable n) hM)]
  have hb (ω : PacketSample) : ‖f (packetTailSum 1 ω)-f (finiteShift n ω)‖ ≤ K*(4*boxWidth (1+n)) := by
    apply (pairedHead_lipschitz width0 _ _).trans
    apply mul_le_mul_of_nonneg_left _ hk
    rw [show u-packetTailSum 1 ω-(u-finiteShift n ω) = -(packetTailSum 1 ω-finiteShift n ω) by ring, abs_neg]
    exact packetTailSum_error 1 n ω
  have hb' := norm_integral_le_of_norm_le_const (μ := packetPathLaw 1) (ae_of_all _ hb)
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at hb'
  apply hb'.trans_eq
  rw [boxWidth, show 1+n+4=n+5 by omega, pow_add]
  ring

private theorem correlation_on {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc (-(1/4)) (1/4))
    (v : ℝ) : packetCorrelation f v = ∫ t in Icc (-(1/4) : ℝ) (1/4), f t * f (t-v) := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ mul_eq_zero_of_left (Function.notMem_support.mp (fun h ↦ ht (hs h))) _)).symm

/-- Uniform approximation of the physical window by finite convolutions of
its own tilted boxes, including the logarithmic Jacobian factor. -/
theorem manuscriptWindow_finite_error : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (y : ℝ),
    |manuscriptWindow y - finiteManuscriptWindow n y| ≤ A/(2:ℝ)^n := by
  obtain ⟨L,hL,herr⟩ := manuscriptPacket_finite_error
  obtain ⟨M,hM⟩ := (compact_of_support_interval manuscriptPacket_support).exists_bound_of_continuous
    manuscriptPacket_continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let K := M+L
  have hK : 0 ≤ K := add_nonneg hM0 hL
  have hfinite (n : ℕ) (t : ℝ) : |finiteManuscriptPacket n t| ≤ K := by
    have h := abs_sub (manuscriptPacket t) (manuscriptPacket t - finiteManuscriptPacket n t)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (hM t) ((herr n t).trans
      (div_le_self hL (one_le_pow₀ (by norm_num) : 1 ≤ (2:ℝ)^n))))
  have hcorr (n : ℕ) (v : ℝ) : |manuscriptAutocorrelation v -
      packetCorrelation (finiteManuscriptPacket n) v| ≤ K*(L/(2:ℝ)^n) := by
    let g := manuscriptPacket
    let f := finiteManuscriptPacket n
    change |packetCorrelation g v - packetCorrelation f v| ≤ _
    rw [correlation_on (f := g) (by simpa [g] using manuscriptPacket_support),
      correlation_on (f := f) (finitePacket_support n)]
    have hg : Continuous (fun t ↦ g t * g (t-v)) :=
      manuscriptPacket_continuous.mul (manuscriptPacket_continuous.comp (continuous_id.sub continuous_const))
    have hf : Continuous (fun t ↦ f t * f (t-v)) :=
      (finitePacket_continuous n).mul ((finitePacket_continuous n).comp (continuous_id.sub continuous_const))
    rw [← integral_sub hg.integrableOn_Icc hf.integrableOn_Icc]
    have hterm (t : ℝ) : ‖g t*g (t-v)-f t*f (t-v)‖ ≤ 2*K*(L/(2:ℝ)^n) := by
      rw [Real.norm_eq_abs, show g t*g (t-v)-f t*f (t-v) =
        g t*(g (t-v)-f (t-v)) + (g t-f t)*f (t-v) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul ((hM t).trans (le_add_of_nonneg_right hL))
        (herr n (t-v)) (abs_nonneg _) hK
      have h2 := mul_le_mul (herr n t) (hfinite n (t-v)) (abs_nonneg _) (by positivity)
      change |g t| * |g (t-v)-f (t-v)| + |g t-f t| * |f (t-v)| ≤ _
      exact (add_le_add h1 h2).trans_eq (by change K*(L/2^n)+(L/2^n)*K = 2*K*(L/2^n); ring)
    have hb := norm_setIntegral_le_of_norm_le_const_ae
      (μ := volume) (s := Icc (-(1/4) : ℝ) (1/4)) isCompact_Icc.measure_lt_top (ae_of_all _ hterm)
    rw [Real.volume_real_Icc_of_le (by norm_num)] at hb
    exact hb.trans_eq (by ring)
  refine ⟨3*K*L, by positivity, fun n y ↦ ?_⟩
  have hsf := packetCorrelation_support (r := 1/4) (finitePacket_support n)
  have hsf' : Function.support (finiteManuscriptWindow n) ⊆ Ioc (1/2) 2 :=
    logPacketWindow_support (by convert hsf using 1; norm_num)
  by_cases hy : y ∈ Ioc (1/2 : ℝ) 2
  · have hpos : 0 < y := lt_trans (by norm_num) hy.1
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hy.1.le
    rw [one_div, Real.log_inv] at hlog
    have hfac : Real.exp (-Real.log y/2) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] :
        -Real.log y/2 ≤ 1)).trans Real.exp_one_lt_three.le
    rw [manuscriptWindow, finiteManuscriptWindow, logPacketWindow, logPacketWindow, if_pos hpos,
      if_pos hpos, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hfac (hcorr n (Real.log y)) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [Function.notMem_support.mp (fun h ↦ hy (manuscriptWindow_support h)),
      Function.notMem_support.mp (fun h ↦ hy (hsf' h)), sub_zero, abs_zero]
    positivity

end CompactDualHeight

open CompactDualHeight
namespace CompactDualSpectrum.FloorIteration

/-- Once 2^n reaches sqrt(x), dropping the infinite tail of tilted boxes
changes the arithmetic sum by at most a fixed multiple of sqrt(x). -/
theorem manuscript_split_truncation_sqrt : ∃ A : ℝ, 0 ≤ A ∧ ∀ {x : ℝ} (n : ℕ),
    0 < x → Real.sqrt x ≤ (2:ℝ)^n →
    |splitDifference manuscriptWindow x - splitDifference (finiteManuscriptWindow n) x|
      ≤ A * Real.sqrt x := by
  obtain ⟨L,hL,herr⟩ := manuscriptWindow_finite_error
  refine ⟨24*Real.log 4*L, by positivity, fun {x} n hx hn ↦ ?_⟩
  apply (splitDifference_approximation _ _ (div_nonneg hL (by positivity)) (herr n) hx).trans
  have h : x ≤ Real.sqrt x * (2:ℝ)^n := calc
    _ = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
  calc
    _ = (24*Real.log 4*L)*(x/(2:ℝ)^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr h) (by positivity)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualHeight.manuscriptPacket_finite_error
#print axioms CompactDualHeight.manuscriptWindow_finite_error
#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_truncation_sqrt
