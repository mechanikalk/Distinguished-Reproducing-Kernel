import ManuscriptPrimeIntervals
import Mathlib.MeasureTheory.Measure.Support

noncomputable section
open Set Finset MeasureTheory CompactDualHeight
namespace CompactDualSpectrum.FloorIteration

/-- A support point of the tail law supplies a common open interval on
which two translated copies of the first paired box are positive. -/
theorem manuscriptWindow_pos_of_abs_log_lt {y : ℝ} (hy : 0 < y) (hv : |Real.log y| < 1/4) :
    0 < manuscriptWindow y := by
  let μ := packetTailLaw 1
  have hm : μ ≠ 0 := by
    intro he
    have : μ univ = 1 := measure_univ
    simp [he] at this
  obtain ⟨c,hc⟩ := Measure.nonempty_support hm
  let h := boxWidth 0
  have hh : 0 < h := by norm_num [h,boxWidth]
  have hg (v : ℝ) (hvc : |v-c| < 2*h) : 0 < manuscriptPacket v := by
    let f := fun t : ℝ ↦ pairedHead h (v-t)
    have hcont : Continuous f := (pairedHead_continuous hh).comp (continuous_const.sub continuous_id)
    have hfp : 0 < f c := by
      rw [show f c = pairedHead h (v-c) by rfl, pairedHead_eq hh, max_eq_left (by linarith)]
      exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (by positivity [Real.sinh_pos_iff.mpr hh])
    have hi : Integrable f μ :=
      (integrable_const (pairedHead h 0)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall
        fun t ↦ by simpa [f,Real.norm_eq_abs,abs_of_nonneg (pairedHead_nonneg hh _)] using pairedHead_le_center hh (v-t))
    change 0 < ∫ t, f t ∂μ
    apply (integral_pos_iff_support_of_nonneg (fun _ ↦ pairedHead_nonneg hh _) hi).mpr
    exact (Measure.mem_support_iff_forall c).mp hc _ (hcont.isOpen_support.mem_nhds hfp.ne')
  let v := Real.log y
  have h₁ : |(c+v/2)-c| < 2*h := by
    rw [add_sub_cancel_left,abs_div]
    norm_num [h,boxWidth,v] at *
    linarith
  have h₂ : |(c+v/2-v)-c| < 2*h := by
    simpa only [show (c+v/2-v)-c = -((c+v/2)-c) by ring,abs_neg] using h₁
  have hcont := manuscriptPacket_continuous.mul
    (manuscriptPacket_continuous.comp (continuous_id.sub (continuous_const (y := v))))
  have hcp := (compact_of_support_interval manuscriptPacket_support).mul_right
    (f' := fun t : ℝ ↦ manuscriptPacket (t-v))
  have hcorr : 0 < manuscriptAutocorrelation v :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hcp
      (fun t ↦ mul_nonneg (manuscriptPacket_nonneg t) (manuscriptPacket_nonneg _))
      (mul_pos (hg _ h₁) (hg _ h₂)).ne'
  exact (show 0 < Real.exp (-Real.log y/2) * manuscriptAutocorrelation v from
    mul_pos (Real.exp_pos _) hcorr) |> fun H ↦ by simpa [manuscriptWindow,logPacketWindow,hy,v] using H

/-- Translating by more than the half-width moves the two ends of the
overlap to disjoint halves of the support. Their combined L² mass is at
most the total L² mass. -/
private theorem correlation_le_half {g : ℝ → ℝ} {r a : ℝ} (ha : r < a)
    (hc : Continuous g) (hs : Function.support g ⊆ Icc (-r) r) :
    2 * packetCorrelation g a ≤ packetCorrelation g 0 := by
  let f := fun t : ℝ ↦ g t * g t
  let L := (Ioi (0:ℝ)).indicator f
  let R := (Iic (0:ℝ)).indicator f
  have hcs := compact_of_support_interval hs
  have hf : Integrable f := (hc.mul hc).integrable_of_hasCompactSupport (hcs.mul_right)
  have hL : Integrable L := hf.indicator measurableSet_Ioi
  have hR : Integrable R := hf.indicator measurableSet_Iic
  have hprod : Integrable (fun t : ℝ ↦ g t * g (t-a)) :=
    (hc.mul (hc.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport hcs.mul_right
  have hcomp : ∀ t : ℝ, 2*(g t * g (t-a)) ≤ L t + R (t-a) := by
    intro t
    by_cases hg : g t = 0
    · simp only [hg,zero_mul,mul_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ mul_self_nonneg _) _)
        (indicator_nonneg (fun _ _ ↦ mul_self_nonneg _) _)
    by_cases hg' : g (t-a) = 0
    · simp only [hg',mul_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ mul_self_nonneg _) _)
        (indicator_nonneg (fun _ _ ↦ mul_self_nonneg _) _)
    have ht := hs hg
    have hv := hs hg'
    have h₁ : t ∈ Ioi (0:ℝ) := by have := hv.1; change 0<t; linarith
    have h₂ : t-a ∈ Iic (0:ℝ) := by have := ht.2; change t-a≤0; linarith
    simp only [L,R,indicator_of_mem h₁,indicator_of_mem h₂,f]
    nlinarith [sq_nonneg (g t-g (t-a))]
  have hsum (t : ℝ) : L t+R t = f t := by
    by_cases ht : 0<t <;> simp [L,R,ht,not_le_of_gt,le_of_not_gt]
  calc
    2 * packetCorrelation g a = ∫ t, 2*(g t*g (t-a)) := (integral_const_mul _ _).symm
    _ ≤ ∫ t, L t + R (t-a) := integral_mono (hprod.const_mul _) (hL.add (hR.comp_sub_right a)) hcomp
    _ = (∫ t, L t) + ∫ t, R t := by
      rw [integral_add hL (hR.comp_sub_right a)]
      exact congrArg _ (by simpa [sub_eq_add_neg] using integral_add_right_eq_self R (-a))
    _ = packetCorrelation g 0 := by
      rw [← integral_add hL hR]
      simp only [hsum, packetCorrelation, sub_zero, f]

private theorem finite_window_crossing {W : ℝ → ℝ} (hc : Continuous W)
    (h1 : 0 < W 1) (hn : ∀ t, 0 ≤ W t)
    (hlo : ∀ t : ℝ, t ≤ 1/2 → W t = 0)
    (hhi : ∀ t : ℝ, 17/10 ≤ t → W t = 0)
    (h₁₃ : 2*W (13/10) ≤ W 1) (h₁₀ : W (10/13) ≤ (3/4)*W 1) :
    0 < splitDifference W 5 ∧ splitDifference W (13/2) < 0 ∧
      ∃ x ∈ Ioo (5:ℝ) (13/2), splitDifference W x = 0 := by
  let P : Finset ℕ := {5,13,17}
  let F := fun y : ℝ ↦ ∑ p ∈ P, PrimeTorus.primeWeight W y p
  have hcut (y : ℝ) (hy : y ∈ Icc (5:ℝ) (13/2)) : splitDifference W y = F y := by
    have lower : 20 ≤ ⌊4*y⌋₊ := Nat.le_floor (by have := hy.1; push_cast; linarith)
    have upper : ⌊4*y⌋₊ ≤ 26 := Nat.floor_le_of_le (by have := hy.2; push_cast; linarith)
    have hsN (N : ℕ) (hN : 20 ≤ N) (hN' : N ≤ 26) : PrimeTorus.splitPrimes N = P := by
      interval_cases N <;> decide
    simp only [splitDifference, PrimeTorus.primeSum, F, PrimeTorus.primeWeight, hsN _ lower upper,
      mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  have hlogs : 3*Real.log 5 < 2*Real.log 13 := by
    have H := Real.log_lt_log (by norm_num : 0 < (5:ℝ)^3) (by norm_num : (5:ℝ)^3 < 13^2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using H
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have h17 : 0 < Real.log 17 := Real.log_pos (by norm_num)
  have hf5 : 0 < F 5 := by
    norm_num [F,P,PrimeTorus.primeWeight]
    have he : Real.log 13 < 2*Real.log 5 := by
      have H := Real.log_lt_log (by norm_num : (0:ℝ)<13) (by norm_num : (13:ℝ)<5^2)
      simpa only [Real.log_pow,Nat.cast_ofNat] using H
    norm_num [hlo _ (le_refl ((1:ℝ)/2)),
      hhi _ (by norm_num : (17:ℝ)/10 ≤ 13/5), hhi _ (by norm_num : (17:ℝ)/10 ≤ 17/5),
      hhi _ (le_refl ((17:ℝ)/10))]
    nlinarith [mul_pos (sub_pos.mpr he) h1, mul_nonneg h13.le (sub_nonneg.mpr h₁₃)]
  have hf13 : F (13/2) < 0 := by
    norm_num [F,P,PrimeTorus.primeWeight]
    norm_num [hhi _ (by norm_num : (17:ℝ)/10 ≤ 2), hhi _ (by norm_num : (17:ℝ)/10 ≤ 34/13),
      hlo _ (by norm_num : (5:ℝ)/13 ≤ 1/2)]
    nlinarith [mul_pos (sub_pos.mpr hlogs) h1,
      mul_nonneg h5.le (sub_nonneg.mpr h₁₀), mul_nonneg h17.le (hn (17/13))]
  have hI : (5:ℝ) ≤ 13/2 := by norm_num
  have hcont : ContinuousOn F (Icc (5:ℝ) (13/2)) := by
    apply continuousOn_finset_sum
    intro p _
    change ContinuousOn (fun y : ℝ ↦ 2*Real.log p * (2*W (p/y) - W (p/(2*y)))) _
    fun_prop (disch := intro y hy; have := hy.1; dsimp at *; linarith)
  obtain ⟨x, hx, he⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr hI)
    (left_mem_Icc.mpr hI) hcont (show 0 ∈ Icc (F (13/2)) (F 5) from ⟨hf13.le,hf5.le⟩)
  refine ⟨by rwa [hcut 5 (left_mem_Icc.mpr hI)], by rwa [hcut _ (right_mem_Icc.mpr hI)],
    x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, (hcut _ hx).trans he⟩

/-- The original fixed smooth window has an exact frequency-one cancellation
strictly between physical scales five and thirteen halves. The signs at both
ends are determined by the split primes 5, 13 and 17 and by the half-width
of the logarithmic autocorrelation. -/
theorem manuscript_split_zero_between_five_and_thirteen_halves :
    0 < splitDifference manuscriptWindow 5 ∧ splitDifference manuscriptWindow (13/2) < 0 ∧
      ∃ x ∈ Ioo (5:ℝ) (13/2), splitDifference manuscriptWindow x = 0 := by
  let t := (13:ℝ)/10
  have hpos : 0 < t := by norm_num [t]
  have ht : 1/4 < Real.log t := by
    have hx : Real.exp 1 < t^4 := (Real.exp_one_lt_d9.trans (by norm_num [t]))
    have hl := Real.log_lt_log (Real.exp_pos 1) hx
    rw [Real.log_exp,Real.log_pow] at hl
    norm_num at hl
    linarith
  have hhalf := correlation_le_half ht manuscriptPacket_continuous manuscriptPacket_support
  change 2*manuscriptAutocorrelation (Real.log t) ≤ manuscriptAutocorrelation 0 at hhalf
  have hR : 0 ≤ manuscriptAutocorrelation (Real.log t) :=
    integral_nonneg (fun v ↦ mul_nonneg (manuscriptPacket_nonneg v) (manuscriptPacket_nonneg _))
  have hzero : manuscriptWindow 1 = manuscriptAutocorrelation 0 := by
    simp [manuscriptWindow,logPacketWindow]
  apply finite_window_crossing manuscriptWindow_continuous manuscriptWindow_one_pos manuscriptWindow_nonneg
  · intro v hv
    by_contra h
    exact (not_lt_of_ge hv) (manuscriptWindow_support h).1
  · intro v hv
    have hvpos : 0 < v := by linarith
    have hlarge : Real.exp 1 < v^2 := Real.exp_one_lt_d9.trans (by nlinarith [sq_nonneg (v-17/10)])
    have hlog := Real.log_lt_log (Real.exp_pos 1) hlarge
    rw [Real.log_exp,Real.log_pow] at hlog
    have hvan : manuscriptAutocorrelation (Real.log v) = 0 := by
      by_contra hn
      have := (manuscriptAutocorrelation_support hn).2
      norm_num at hlog
      linarith
    simp [manuscriptWindow,logPacketWindow,hvpos,hvan]
  · change 2*manuscriptWindow t ≤ manuscriptWindow 1
    rw [hzero]
    simp only [manuscriptWindow, logPacketWindow, if_pos hpos]
    have he : Real.exp (-Real.log t/2) ≤ 1 := (Real.exp_le_one_iff).mpr (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hR]
  · have he : Real.exp (Real.log t/2) ≤ 3/2 := by
      rw [Real.exp_half,Real.exp_log hpos, Real.sqrt_le_iff]
      norm_num [t]
    rw [hzero,show (10:ℝ)/13 = 1/t by norm_num [t]]
    simp only [manuscriptWindow,logPacketWindow,if_pos (one_div_pos.mpr hpos),
      Real.log_div one_ne_zero hpos.ne',Real.log_one,zero_sub,neg_neg,manuscriptAutocorrelation_even]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hR]

end CompactDualSpectrum.FloorIteration

namespace CompactDualSpectrum.FloorIteration

/-- An exact nonzero balance of prime 5 against primes 13 and 17 at the
arithmetic frequency. All other split primes are outside this cutoff. -/
theorem manuscript_nonzero_split_prime_balance :
    ∃ x ∈ Ioo (5:ℝ) (13/2), splitDifference manuscriptWindow x = 0 ∧
      0 < 2*Real.log 5 * manuscriptWindow (5/x) ∧
      2*Real.log 5 * manuscriptWindow (5/x) =
        Real.log 13 * manuscriptWindow (13/(2*x)) + Real.log 17 * manuscriptWindow (17/(2*x)) := by
  obtain ⟨x, hx, hz⟩ := manuscript_split_zero_between_five_and_thirteen_halves.2.2
  have hx0 : 0 < x := by linarith [hx.1]
  have hcut (N : ℕ) (hl : 20 ≤ N) (hu : N ≤ 26) :
      PrimeTorus.splitPrimes N = {5,13,17} := by interval_cases N <;> decide
  have hN := hcut ⌊4*x⌋₊ (Nat.le_floor (by have := hx.1; push_cast; linarith))
    (Nat.floor_le_of_le (by have := hx.2; push_cast; linarith))
  have hvan (t : ℝ) (h : t ≤ 1/2 ∨ 2 < t) : manuscriptWindow t = 0 := by
    by_contra hn
    obtain ⟨hl,hu⟩ := manuscriptWindow_support hn
    rcases h with h | h <;> linarith
  have h13 : manuscriptWindow (13/x) = 0 := hvan _ (Or.inr ((lt_div_iff₀ hx0).mpr (by linarith [hx.2])))
  have h17 : manuscriptWindow (17/x) = 0 := hvan _ (Or.inr ((lt_div_iff₀ hx0).mpr (by linarith [hx.2])))
  have h5 : manuscriptWindow (5/(2*x)) = 0 := hvan _ (Or.inl ((div_le_iff₀ (by positivity)).mpr (by linarith [hx.1])))
  have he := hz
  norm_num [splitDifference,PrimeTorus.primeSum,hN,h13,h17,h5] at he
  have eqn : 2*Real.log 5 * manuscriptWindow (5/x) =
      Real.log 13 * manuscriptWindow (13/(2*x)) + Real.log 17 * manuscriptWindow (17/(2*x)) := by
    linarith
  refine ⟨x,hx,hz,?_,eqn⟩
  have hlog : Real.log (6/5) < 1/4 := by
    have H := Real.log_lt_log (by norm_num : (0:ℝ)<(6/5)^4)
      (show ((6:ℝ)/5)^4 < Real.exp 1 from lt_trans (by norm_num) Real.exp_one_gt_d9)
    rw [Real.log_pow,Real.log_exp] at H
    norm_num at H
    linarith
  have hpos (y : ℝ) (hl : 5/6 ≤ y) (hu : y ≤ 6/5) : 0 < manuscriptWindow y := by
    have hy : 0 < y := by linarith
    apply manuscriptWindow_pos_of_abs_log_lt hy
    have low := Real.log_le_log (by norm_num : (0:ℝ)<5/6) hl
    have up := Real.log_le_log hy hu
    rw [show (5:ℝ)/6 = ((6:ℝ)/5)⁻¹ by norm_num,Real.log_inv] at low
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  by_cases hm : x ≤ 6
  · apply mul_pos (by positivity)
    exact hpos _ ((le_div_iff₀ hx0).mpr (by linarith)) ((div_le_iff₀ hx0).mpr (by linarith [hx.1]))
  · rw [eqn]
    apply add_pos_of_pos_of_nonneg (mul_pos (Real.log_pos (by norm_num)) _) (mul_nonneg
      (Real.log_nonneg (by norm_num)) (manuscriptWindow_nonneg _))
    exact hpos _ ((le_div_iff₀ (by positivity)).mpr (by linarith [hx.2]))
      ((div_le_iff₀ (by positivity)).mpr (by linarith))

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_zero_between_five_and_thirteen_halves
#print axioms CompactDualSpectrum.FloorIteration.manuscriptWindow_pos_of_abs_log_lt
#print axioms CompactDualSpectrum.FloorIteration.manuscript_nonzero_split_prime_balance
