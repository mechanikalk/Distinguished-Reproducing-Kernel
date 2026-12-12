import ManuscriptPacketDensity
import ManuscriptPacketLaw
import ManuscriptPacketHead

open MeasureTheory Set Function

noncomputable section
namespace CompactDualHeight

/-- The author's infinite convolution, with the first paired box retained as
a density and the remaining independent pairs integrated against their law. -/
def manuscriptPacket : ℝ → ℝ := shiftAverage (packetTailLaw 1) (pairedHead (boxWidth 0))

/-- The autocorrelation in the logarithmic coordinate of the manuscript. -/
def manuscriptAutocorrelation : ℝ → ℝ := packetCorrelation manuscriptPacket

/-- The manuscript's fixed radial test, extended by zero off the positive half-line. -/
def manuscriptWindow : ℝ → ℝ := logPacketWindow manuscriptAutocorrelation

private theorem headWidth_pos : 0 < boxWidth 0 := by norm_num [boxWidth]

theorem manuscriptPacket_continuous : Continuous manuscriptPacket :=
  shiftAverage_continuous _ (pairedHead_continuous headWidth_pos)
    (compact_of_support_interval (pairedHead_support headWidth_pos))

theorem manuscriptPacket_support : Function.support manuscriptPacket ⊆ Icc (-(1/4)) (1/4) := by
  have h := shiftAverage_support (pairedHead_support headWidth_pos) (packetTailLaw_bound 1)
  norm_num [manuscriptPacket, boxWidth] at h ⊢
  exact h

theorem manuscriptPacket_nonneg (u : ℝ) : 0 ≤ manuscriptPacket u :=
  integral_nonneg fun _ ↦ pairedHead_nonneg headWidth_pos _

theorem manuscriptAutocorrelation_continuous : Continuous manuscriptAutocorrelation :=
  packetCorrelation_continuous manuscriptPacket_continuous manuscriptPacket_support

theorem manuscriptAutocorrelation_support :
    Function.support manuscriptAutocorrelation ⊆ Icc (-1/2) (1/2) := by
  have h := packetCorrelation_support (f := manuscriptPacket) manuscriptPacket_support
  norm_num [manuscriptAutocorrelation] at h ⊢
  exact h

theorem manuscriptWindow_continuous : Continuous manuscriptWindow :=
  logPacketWindow_continuous manuscriptAutocorrelation_continuous manuscriptAutocorrelation_support

theorem manuscriptWindow_support : Function.support manuscriptWindow ⊆ Ioc (1/2) 2 :=
  logPacketWindow_support manuscriptAutocorrelation_support

theorem manuscriptWindow_nonneg (u : ℝ) : 0 ≤ manuscriptWindow u := by
  unfold manuscriptWindow logPacketWindow
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun t ↦
      mul_nonneg (manuscriptPacket_nonneg _) (manuscriptPacket_nonneg _))
  · rfl

theorem manuscriptWindow_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, 0 ≤ manuscriptWindow u ∧ manuscriptWindow u ≤ B := by
  have h := (compact_of_support_interval (manuscriptWindow_support.trans Ioc_subset_Icc_self)).isCompact_range
    manuscriptWindow_continuous
  obtain ⟨B,hB⟩ := h.bddAbove
  exact ⟨B, (manuscriptWindow_nonneg 1).trans (hB (mem_range_self 1)),
    fun u ↦ ⟨manuscriptWindow_nonneg u, hB (mem_range_self u)⟩⟩

theorem pairedHead_laplace (z : ℂ) (hz : |z.re| ≤ 1/2) :
    (∫ u : ℝ, laplaceIntegrand z (pairedHead (boxWidth 0)) u) = pairedBox 0 z := by
  let h := boxWidth 0
  have hbox : Function.support (rawBox h) ⊆ Icc (-h) h := by
    intro t ht
    by_contra hn
    exact ht (by simp [rawBox,hn])
  have hs := packetCorrelation_laplace (f := rawBox h) z
    (laplaceIntegrand_integrable (rawBox_integrable h) z hbox)
    (laplaceIntegrand_integrable (rawBox_integrable h) (-z) hbox)
  change (∫ u : ℝ, laplaceIntegrand z (packetCorrelation (rawBox h)) u) = _
  rw [hs]
  have hpm (w : ℂ) (hw : |w.re| ≤ 1/2) : 1+w ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith [(abs_le.mp hw).1]
  change (∫ t : ℝ, Complex.exp (z*t) * (rawBox h t : ℂ)) *
    (∫ t : ℝ, Complex.exp (-z*t) * (rawBox h t : ℂ)) = _
  rw [rawBox_laplace headWidth_pos z (hpm z hz),
    rawBox_laplace headWidth_pos (-z) (hpm (-z) (by simpa using hz))]
  simp only [pairedBox, sub_eq_add_neg]

theorem manuscriptPacket_laplace (z : ℂ) (hz : |z.re| ≤ 1/2) :
    (∫ t : ℝ, laplaceIntegrand z manuscriptPacket t) = boxResponse z := by
  have hH := pairedHead_continuous headWidth_pos
  have hs := pairedHead_support headWidth_pos
  have htail : Multipliable (fun i : ℕ ↦ pairedBox (i+1) z) := by
    simpa only [Nat.add_comm 1] using multipliable_tail_pairedBox 1 z hz
  have hμ := exp_integrable_of_interval z (packetTailLaw_bound 1)
  have hh := laplaceIntegrand_integrable (hH.integrable_of_hasCompactSupport
    (μ := volume) (compact_of_support_interval hs)) z hs
  calc
    _ = (∫ t : ℝ, Complex.exp (z*t) ∂packetTailLaw 1) *
        (∫ t : ℝ, laplaceIntegrand z (pairedHead (boxWidth 0)) t) :=
      laplace_shiftAverage (packetTailLaw 1) z (pairedHead (boxWidth 0)) hμ hh
    _ = (∏' i : ℕ, pairedBox (1+i) z) * pairedBox 0 z :=
      congrArg₂ (· * ·) (packetTailLaw_laplace 1 z hz) (pairedHead_laplace z hz)
    _ = boxResponse z := by
      change _ = ∏' i : ℕ, pairedBox i z
      rw [tprod_eq_zero_mul' (f := fun i : ℕ ↦ pairedBox i z) htail]
      simpa only [Nat.add_comm 1] using
        mul_comm (∏' i : ℕ, pairedBox (1+i) z) (pairedBox 0 z)

theorem manuscriptAutocorrelation_laplace (z : ℂ) (hs : |z.re| ≤ 1/2) :
    (∫ u : ℝ, laplaceIntegrand z manuscriptAutocorrelation u) = boxResponse z^2 := by
  have hi := manuscriptPacket_continuous.integrable_of_hasCompactSupport
    (μ := volume) (compact_of_support_interval manuscriptPacket_support)
  have heven : boxResponse (-z) = boxResponse z := by
    unfold boxResponse
    congr 1
    ext i
    simp [pairedBox, sub_eq_add_neg, mul_comm]
  change (∫ u : ℝ, laplaceIntegrand z (packetCorrelation manuscriptPacket) u) = boxResponse z^2
  rw [packetCorrelation_laplace z (laplaceIntegrand_integrable hi z manuscriptPacket_support)
    (laplaceIntegrand_integrable hi (-z) manuscriptPacket_support), manuscriptPacket_laplace z hs,
    manuscriptPacket_laplace (-z) (by simpa only [Complex.neg_re,abs_neg] using hs), heven, pow_two]

theorem manuscriptWindow_mellin (s : ℂ) (hs : |(s-1/2).re| ≤ 1/2) :
    mellin (fun y ↦ (manuscriptWindow y : ℂ)) s = boxResponse (s-1/2)^2 :=
  (mellin_logPacketWindow manuscriptAutocorrelation s).trans (manuscriptAutocorrelation_laplace _ hs)

theorem manuscriptWindow_mellin_ne_zero (s : ℂ) (hs : |(s-1/2).re| ≤ 1/2) :
    mellin (fun y ↦ (manuscriptWindow y : ℂ)) s ≠ 0 := by
  rw [manuscriptWindow_mellin s hs]
  exact pow_ne_zero _ (boxResponse_ne_zero _ hs)

theorem manuscriptWindow_one_pos : 0 < manuscriptWindow 1 := by
  have hex : ∃ u : ℝ, manuscriptPacket u ≠ 0 := by
    by_contra! h
    have hL := manuscriptPacket_laplace 0 (by norm_num)
    simp [laplaceIntegrand, h] at hL
    exact boxResponse_ne_zero 0 (by norm_num) hL.symm
  obtain ⟨u,hu⟩ := hex
  have hc := manuscriptPacket_continuous
  have hcompact := compact_of_support_interval manuscriptPacket_support
  have hpos := (hc.mul hc).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) (HasCompactSupport.mul_left hcompact) (fun t ↦ mul_self_nonneg _)
    (mul_ne_zero hu hu)
  simpa [manuscriptWindow, logPacketWindow, manuscriptAutocorrelation, packetCorrelation] using hpos


/-- The infinite convolution has total mass one. This follows also by
evaluating its measure and density transforms at zero. -/
theorem manuscriptPacket_integral : (∫ t : ℝ, manuscriptPacket t) = 1 := by
  have h0 : boxResponse 0 = 1 := by
    simpa using (packetLaw_laplace 0 (by norm_num)).symm
  have h := manuscriptPacket_laplace 0 (by norm_num)
  rw [h0] at h
  simpa [laplaceIntegrand, integral_complex_ofReal] using h

private theorem pairedHead_le_sixteen (u : ℝ) : pairedHead (boxWidth 0) u ≤ 16 := by
  let h := boxWidth 0
  have hr : h = 1/16 := by norm_num [h,boxWidth]
  have hs := Real.self_le_sinh_iff.mpr headWidth_pos.le
  have hp : 0 < Real.sinh h := Real.sinh_pos_iff.mpr headWidth_pos
  have he : Real.exp h ≤ 2 := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp (by rw [hr]; linarith [Real.log_two_gt_d9])
  have hc : Real.cosh h ≤ 2 := by linarith [Real.cosh_add_sinh h]
  apply (pairedHead_le_center headWidth_pos u).trans
  change pairedHead h 0 ≤ _
  rw [pairedHead_eq headWidth_pos, abs_zero, sub_zero,
    max_eq_left (by linarith : 0 ≤ 2*h), Real.sinh_two_mul, div_le_iff₀ (by positivity)]
  change h ≤ Real.sinh h at hs
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hp.le,
    mul_nonneg (show 0 ≤ 16*Real.sinh h-1 by linarith) hp.le]

theorem manuscriptPacket_le_sixteen (u : ℝ) : manuscriptPacket u ≤ 16 := by
  change (∫ t : ℝ, pairedHead (boxWidth 0) (u-t) ∂packetTailLaw 1) ≤ _
  calc
    _ ≤ ∫ _t : ℝ, (16:ℝ) ∂packetTailLaw 1 := integral_mono_of_nonneg
      (ae_of_all _ (fun _ ↦ pairedHead_nonneg headWidth_pos _)) (integrable_const _)
      (ae_of_all _ (fun t ↦ pairedHead_le_sixteen (u-t)))
    _ = _ := by simp

/-- The numerical envelope used in the dyadic prime-window estimates. -/
theorem manuscriptWindow_le_thirtyTwo (y : ℝ) : manuscriptWindow y ≤ 32 := by
  by_cases hzero : manuscriptWindow y = 0
  · rw [hzero]; norm_num
  have hy := manuscriptWindow_support hzero
  have hy0 : 0 < y := (by norm_num : (0:ℝ) < 1/2).trans hy.1
  have hR : manuscriptAutocorrelation (Real.log y) ≠ 0 := by
    intro hR
    exact hzero (by simp [manuscriptWindow,logPacketWindow,hy0,hR])
  have hlog := (manuscriptAutocorrelation_support hR).1
  have he : Real.exp (-Real.log y/2) ≤ 2 :=
    (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp (by linarith [Real.log_two_gt_d9])
  have hgi := manuscriptPacket_continuous.integrable_of_hasCompactSupport
    (μ := volume) (compact_of_support_interval manuscriptPacket_support)
  have hA : manuscriptAutocorrelation (Real.log y) ≤ 16 := by
    change (∫ t : ℝ, manuscriptPacket t * manuscriptPacket (t-Real.log y)) ≤ _
    calc
      _ ≤ ∫ t : ℝ, manuscriptPacket t * 16 := integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ mul_nonneg (manuscriptPacket_nonneg _) (manuscriptPacket_nonneg _))
        (hgi.mul_const _) (ae_of_all _ fun _ ↦
          mul_le_mul_of_nonneg_left (manuscriptPacket_le_sixteen _) (manuscriptPacket_nonneg _))
      _ = _ := by rw [integral_mul_const, manuscriptPacket_integral, one_mul]
  rw [manuscriptWindow, logPacketWindow, if_pos hy0]
  calc
    _ ≤ Real.exp (-Real.log y/2) * 16 := mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
    _ ≤ 2 * 16 := by gcongr
    _ = 32 := by norm_num

end CompactDualHeight
#print axioms CompactDualHeight.manuscriptPacket_laplace
#print axioms CompactDualHeight.manuscriptWindow_mellin
#print axioms CompactDualHeight.manuscriptWindow_mellin_ne_zero
#print axioms CompactDualHeight.manuscriptWindow_continuous
#print axioms CompactDualHeight.manuscriptWindow_support
#print axioms CompactDualHeight.manuscriptWindow_bounded
#print axioms CompactDualHeight.manuscriptWindow_one_pos
#print axioms CompactDualHeight.manuscriptPacket_integral
#print axioms CompactDualHeight.manuscriptWindow_le_thirtyTwo
