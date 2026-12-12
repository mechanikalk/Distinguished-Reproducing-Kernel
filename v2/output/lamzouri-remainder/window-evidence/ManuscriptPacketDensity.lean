import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

open MeasureTheory Set Filter Function
set_option backward.isDefEq.respectTransparency false
open scoped Topology Convolution

noncomputable section
namespace CompactDualHeight

/-- The radial weight obtained from the autocorrelation on the log scale. -/
def logPacketWindow (R : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-Real.log y / 2) * R (Real.log y) else 0

/-- Multiplying a density by its bilateral Laplace kernel. -/
def laplaceIntegrand (z : ℂ) (f : ℝ → ℝ) (u : ℝ) : ℂ :=
  Complex.exp (z * (u : ℂ)) * (f u : ℂ)

/-- Change variables y=exp(u), including the Jacobian and the weight y^(-1/2). -/
theorem mellin_logPacketWindow (R : ℝ → ℝ) (s : ℂ) :
    mellin (fun y ↦ (logPacketWindow R y : ℂ)) s =
      ∫ u : ℝ, laplaceIntegrand (s-1/2) R u := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ (y : ℂ)^(s-1) * (logPacketWindow R y : ℂ))
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  rw [mellin]
  change (∫ y : ℝ in Ioi 0, (y : ℂ)^(s-1) * (logPacketWindow R y : ℂ)) = _
  rw [h]
  apply integral_congr_ae
  filter_upwards with u
  rw [abs_of_pos (Real.exp_pos u), logPacketWindow, if_pos (Real.exp_pos u), Real.log_exp]
  rw [Complex.real_smul, Complex.ofReal_mul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'), ← Complex.ofReal_log (Real.exp_pos u).le,
    Real.log_exp]
  push_cast
  simp only [laplaceIntegrand, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem logPacketWindow_support {R : ℝ → ℝ} (hs : Function.support R ⊆ Icc (-1/2) (1/2)) :
    Function.support (logPacketWindow R) ⊆ Ioc (1/2) 2 := by
  intro y hy
  have hp : 0 < y := by
    by_contra! hn
    exact hy (by simp [logPacketWindow, hn.not_gt])
  have hlog : Real.log y ∈ Function.support R := by
    intro h
    exact hy (by simp [logPacketWindow, hp, h])
  obtain ⟨hl, hh⟩ := hs hlog
  have hlow : Real.log (1/2) < -1/2 := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_two_gt_d9]
  have hhigh : (1:ℝ)/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  constructor
  · exact (Real.log_lt_log_iff (by norm_num) hp).mp (hl.trans_lt' hlow)
  · exact ((Real.log_lt_log_iff hp (by norm_num)).mp (hh.trans_lt hhigh)).le

theorem logPacketWindow_continuous {R : ℝ → ℝ} (hc : Continuous R)
    (hs : Function.support R ⊆ Icc (-1/2) (1/2)) : Continuous (logPacketWindow R) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : 0 < y
  · have H : ContinuousAt (fun t : ℝ ↦ Real.exp (-Real.log t / 2) * R (Real.log t)) y := by
      fun_prop (disch := exact hy.ne')
    exact H.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hy] with t ht; simp [logPacketWindow,ht])
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show y < 1/2 by linarith)] with t ht
    exact notMem_support.mp (fun hm ↦ (not_lt_of_ge ht.le) ((logPacketWindow_support hs hm).1))

/-- Smoothness of a compactly supported logarithmic density passes through
the radial change of coordinates, including at the origin. -/
theorem logPacketWindow_contDiff {R : ℝ → ℝ} {n : WithTop ℕ∞} (hc : ContDiff ℝ n R)
    (hs : Function.support R ⊆ Icc (-1/2) (1/2)) : ContDiff ℝ n (logPacketWindow R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : 0 < y
  · have H : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp (-Real.log t / 2) * R (Real.log t)) y := by
      fun_prop (disch := exact hy.ne')
    exact H.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hy] with t ht; simp [logPacketWindow,ht])
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show y < 1/2 by linarith)] with t ht
    exact notMem_support.mp (fun hm ↦ (not_lt_of_ge ht.le) ((logPacketWindow_support hs hm).1))

/-- A convolution with a finite shift law written in physical log coordinates. -/
def shiftAverage (μ : Measure ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t : ℝ, f (u-t) ∂μ

theorem shiftAverage_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hc : Continuous f) (hf : HasCompactSupport f) : Continuous (shiftAverage μ f) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := hf.continuous_convolution_right (μ := μ) L (f := fun _ : ℝ ↦ (1:ℝ))
    (integrable_const 1).locallyIntegrable hc
  convert h using 1
  ext u
  simp [shiftAverage, L, convolution_def]

theorem shiftAverage_support {μ : Measure ℝ} {r b : ℝ} {f : ℝ → ℝ}
    (hs : Function.support f ⊆ Icc (-r) r) (hμ : ∀ᵐ t ∂μ, |t| ≤ b) :
    Function.support (shiftAverage μ f) ⊆ Icc (-(r+b)) (r+b) := by
  intro x hx
  by_contra hout
  apply hx
  unfold shiftAverage
  apply integral_eq_zero_of_ae
  filter_upwards [hμ] with t ht
  by_contra hf
  apply hout
  obtain ⟨h₁,h₂⟩ := hs hf
  obtain ⟨h₃,h₄⟩ := abs_le.mp ht
  constructor <;> linarith

theorem laplace_convolution (μ : Measure ℝ) [SFinite μ] (z : ℂ) (f g : ℝ → ℝ)
    (hf : Integrable (laplaceIntegrand z f) μ) (hg : Integrable (laplaceIntegrand z g)) :
    (∫ u : ℝ, laplaceIntegrand z (fun x ↦ ∫ t, f t*g (x-t) ∂μ) u) =
      (∫ t, laplaceIntegrand z f t ∂μ) * ∫ t, laplaceIntegrand z g t := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  convert integral_convolution L hf hg using 1
  apply integral_congr_ae
  filter_upwards with u
  rw [laplaceIntegrand, ← integral_complex_ofReal (μ := μ) (f := fun t ↦ f t * g (u-t)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [L, ContinuousLinearMap.mul_apply', laplaceIntegrand, Complex.ofReal_mul,
    Complex.ofReal_sub]
  rw [show z*(u : ℂ) = z*(t : ℂ) + z*(u-t) by ring, Complex.exp_add]
  ring

theorem laplace_shiftAverage (μ : Measure ℝ) [SFinite μ] (z : ℂ) (f : ℝ → ℝ)
    (hμ : Integrable (fun t : ℝ ↦ Complex.exp (z*t)) μ) (hf : Integrable (laplaceIntegrand z f)) :
    (∫ u : ℝ, laplaceIntegrand z (shiftAverage μ f) u) =
      (∫ t : ℝ, Complex.exp (z*t) ∂μ) * ∫ t, laplaceIntegrand z f t := by
  have he : laplaceIntegrand z (fun _ ↦ 1) = (fun t : ℝ ↦ Complex.exp (z*t)) := by
    ext t
    simp [laplaceIntegrand]
  simpa only [he, one_mul, shiftAverage] using
    laplace_convolution μ z (fun _ ↦ 1) f (he.symm ▸ hμ) hf


theorem compact_of_support_interval {f : ℝ → ℝ} {a b : ℝ} (hs : Function.support f ⊆ Icc a b) :
    HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

theorem laplaceIntegrand_integrable {f : ℝ → ℝ} (hf : Integrable f) (z : ℂ)
    {a b : ℝ} (hs : Function.support f ⊆ Icc a b) : Integrable (laplaceIntegrand z f) := by
  let w := fun t : ℝ ↦ Complex.exp (z * (t : ℂ))
  have hc : Continuous w := by dsimp [w]; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hc.norm.continuousOn
  have heq : laplaceIntegrand z f = fun t ↦ (Icc a b).indicator w t * (f t : ℂ) := by
    ext t
    by_cases ht : t ∈ Icc a b
    · simp [laplaceIntegrand, w, ht]
    · have hzero : f t = 0 := notMem_support.mp (fun h ↦ ht (hs h))
      simp [laplaceIntegrand, w, ht, hzero]
  rw [heq]
  apply hf.ofReal.bdd_mul (c := max 0 B) (Measurable.indicator hc.measurable measurableSet_Icc).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht]
    exact (hB (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  · simp [ht]

theorem laplaceIntegrand_neg (f : ℝ → ℝ) (z : ℂ) (u : ℝ) :
    laplaceIntegrand z (fun t ↦ f (-t)) u = laplaceIntegrand (-z) f (-u) := by
  simp [laplaceIntegrand]

/-- The probability law on the shifts lies in a compact interval, hence admits
every exponential moment. -/
theorem exp_integrable_of_interval {μ : Measure ℝ} [IsFiniteMeasure μ] (z : ℂ)
    {b : ℝ} (hμ : ∀ᵐ t ∂μ, |t| ≤ b) : Integrable (fun t : ℝ ↦ Complex.exp (z*t)) μ := by
  have hs : ∀ᵐ t ∂μ, t ∈ Icc (-b) b := hμ.mono fun _ h ↦ abs_le.mp h
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact (show Continuous (fun t : ℝ ↦ Complex.exp (z*t)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc

/-- The autocorrelation uses reflection in the second factor. -/
def packetCorrelation (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ t : ℝ, f t * f (t-u)

theorem packetCorrelation_continuous {f : ℝ → ℝ} (hc : Continuous f)
    {r : ℝ} (hs : Function.support f ⊆ Icc (-r) r) : Continuous (packetCorrelation f) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hr : Function.support (fun t ↦ f (-t)) ⊆ Icc (-r) r := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := hs ht
    constructor <;> linarith
  have H := (compact_of_support_interval hr).continuous_convolution_right (μ := volume) L
    (f := f) hc.locallyIntegrable (hc.comp continuous_neg)
  convert H using 1
  ext t
  simp [packetCorrelation, convolution_def, L]

theorem packetCorrelation_support {f : ℝ → ℝ} {r : ℝ} (hs : Function.support f ⊆ Icc (-r) r) :
    Function.support (packetCorrelation f) ⊆ Icc (-(r+r)) (r+r) := by
  intro x hx
  by_contra hout
  apply hx
  unfold packetCorrelation
  apply integral_eq_zero_of_ae
  filter_upwards with t
  by_contra h
  obtain ⟨hl,hu⟩ := hs (left_ne_zero_of_mul h)
  obtain ⟨h₁,h₂⟩ := hs (right_ne_zero_of_mul h)
  apply hout
  constructor <;> linarith

theorem packetCorrelation_laplace {f : ℝ → ℝ} (z : ℂ) (hp : Integrable (laplaceIntegrand z f))
    (hm : Integrable (laplaceIntegrand (-z) f)) :
    (∫ u : ℝ, laplaceIntegrand z (packetCorrelation f) u) =
      (∫ u : ℝ, laplaceIntegrand z f u) * ∫ u : ℝ, laplaceIntegrand (-z) f u := by
  have hneg : Integrable (laplaceIntegrand z (fun t ↦ f (-t))) := by
    simpa only [funext (laplaceIntegrand_neg f z)] using hm.comp_neg
  have h := laplace_convolution volume z f (fun t ↦ f (-t)) hp hneg
  simpa [neg_sub, packetCorrelation, laplaceIntegrand_neg, integral_neg_eq_self] using h

end CompactDualHeight
#print axioms CompactDualHeight.mellin_logPacketWindow
#print axioms CompactDualHeight.laplace_shiftAverage
