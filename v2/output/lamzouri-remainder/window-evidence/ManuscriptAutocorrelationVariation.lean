import ManuscriptPacketTruncation
import ManuscriptPacketSmoothness

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace CompactDualHeight

private theorem firstBox_pos : 0 < boxWidth 0 := by norm_num [boxWidth]

/-- The explicit first pair has Lipschitz constant at most 65 at its
manuscript half-width 1/16. -/
private theorem firstBox_lip (a b : ℝ) :
    |pairedHead (boxWidth 0) a - pairedHead (boxWidth 0) b| ≤ 65*|a-b| := by
  have he : Real.exp (1/16) ≤ 16/15 := by
    have h := Real.add_one_le_exp (-(1/16:ℝ))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  have hep : Real.exp (1/8) ≤ (16/15:ℝ)^2 := by
    rw [show (1/8:ℝ) = 1/16+1/16 by norm_num, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he 2
  have hem : Real.exp (-(1/8)) ≤ 8/9 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/8)]
  have hc : Real.cosh (2*boxWidth 0) ≤ 65/64 := by
    rw [show 2*boxWidth 0 = 1/8 by norm_num [boxWidth],Real.cosh_eq]
    linarith
  have hs : 1/16 ≤ Real.sinh (boxWidth 0) := by
    convert Real.self_le_sinh_iff.mpr firstBox_pos.le using 1
    norm_num [boxWidth]
  apply (pairedHead_lipschitz firstBox_pos a b).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ (by positivity : 0 < 4*(Real.sinh (boxWidth 0))^2)]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) hs 2]

/-- Averaging shifts of the head under the probability tail preserves its
global Lipschitz bound. -/
theorem manuscriptPacket_lip (a b : ℝ) :
    |manuscriptPacket a - manuscriptPacket b| ≤ 65*|a-b| := by
  let H := pairedHead (boxWidth 0)
  have hc := pairedHead_continuous firstBox_pos
  obtain ⟨M,hM⟩ := (compact_of_support_interval (pairedHead_support firstBox_pos)).exists_bound_of_continuous hc
  have hi (u : ℝ) : Integrable (fun t ↦ H (u-t)) (packetTailLaw 1) :=
    Integrable.of_bound (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
      (ae_of_all _ fun t ↦ hM (u-t))
  change |(∫ t, H (a-t) ∂packetTailLaw 1) - ∫ t, H (b-t) ∂packetTailLaw 1| ≤ _
  rw [← integral_sub (hi a) (hi b)]
  have hh (t : ℝ) : ‖H (a-t)-H (b-t)‖ ≤ 65*|a-b| := by
    simpa only [Real.norm_eq_abs,sub_sub_sub_cancel_right] using firstBox_lip (a-t) (b-t)
  simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := packetTailLaw 1) (ae_of_all _ hh)

/-- The autocorrelation averages translates against the nonnegative
unit-mass manuscript packet. -/
theorem manuscriptAutocorrelation_lip (a b : ℝ) :
    |manuscriptAutocorrelation a - manuscriptAutocorrelation b| ≤ 65*|a-b| := by
  let g := manuscriptPacket
  have hc := manuscriptPacket_continuous
  have hs := compact_of_support_interval manuscriptPacket_support
  have hi (u : ℝ) : Integrable (fun t ↦ g t * g (t-u)) := by
    apply (hc.mul (hc.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
    exact hs.mul_right
  change |(∫ t, g t*g (t-a)) - ∫ t, g t*g (t-b)| ≤ _
  rw [← integral_sub (hi a) (hi b), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ t, g t*(65*|a-b|) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((hc.integrable_of_hasCompactSupport (μ := volume) hs).mul_const _)
      apply ae_of_all
      intro t
      change ‖g t*g (t-a)-g t*g (t-b)‖ ≤ g t*(65*|a-b|)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (manuscriptPacket_nonneg t)]
      apply mul_le_mul_of_nonneg_left _ (manuscriptPacket_nonneg t)
      simpa only [show t-a-(t-b) = -(a-b) by ring, abs_neg] using manuscriptPacket_lip (t-a) (t-b)
    _ = _ := by rw [integral_mul_const,show ∫ t, g t = 1 from manuscriptPacket_integral,one_mul]

theorem manuscriptAutocorrelation_integral : (∫ u : ℝ, manuscriptAutocorrelation u) = 1 := by
  have h₀ : boxResponse 0 = 1 := by simpa using (packetLaw_laplace 0 (by norm_num)).symm
  have h := manuscriptAutocorrelation_laplace 0 (by norm_num)
  simpa [h₀,laplaceIntegrand,integral_complex_ofReal] using h

/-- The derivative vanishes outside an interval of length one, so the
global Lipschitz constant bounds its full integral variation. -/
theorem manuscriptAutocorrelation_deriv_L1_le :
    (∫ u : ℝ, |deriv manuscriptAutocorrelation u|) ≤ 65 := by
  have hder (u : ℝ) : |deriv manuscriptAutocorrelation u| ≤ 65 :=
    norm_deriv_le_of_lip' (f := manuscriptAutocorrelation) (x₀ := u) (C := 65) (by norm_num)
      (.of_forall fun t ↦ manuscriptAutocorrelation_lip t u)
  have hs := closure_minimal manuscriptAutocorrelation_support isClosed_Icc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(1:ℝ)/2) (1/2))
    (fun u hu ↦ by rw [deriv_of_notMem_tsupport (fun h ↦ hu (hs h)),abs_zero])]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-(1:ℝ)/2) (1/2)) (C := 65)
    (f := fun u : ℝ ↦ |deriv manuscriptAutocorrelation u|) (isCompact_Icc (α := ℝ)).measure_lt_top
    (fun u _ ↦ by simpa only [Real.norm_eq_abs,abs_abs] using hder u)
  rw [Real.volume_real_Icc_of_le (by norm_num : (-(1:ℝ)/2) ≤ 1/2),
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  norm_num at h ⊢
  exact h

end CompactDualHeight

#print axioms CompactDualHeight.manuscriptPacket_lip
#print axioms CompactDualHeight.manuscriptAutocorrelation_lip
#print axioms CompactDualHeight.manuscriptAutocorrelation_integral
#print axioms CompactDualHeight.manuscriptAutocorrelation_deriv_L1_le
