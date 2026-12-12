import ManuscriptCompactThetaBounds
import ManuscriptAutocorrelationVariation
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight

private abbrev W := manuscriptWindow
private abbrev A := manuscriptAutocorrelation

private theorem W_diff : Differentiable ℝ W := manuscriptWindow_contDiff.differentiable (by norm_num)
private theorem A_diff : Differentiable ℝ A := manuscriptAutocorrelation_contDiff.differentiable (by norm_num)

private theorem window_integrable_deriv : Integrable (fun u : ℝ ↦ |deriv W u|) := by
  have h : HasCompactSupport W := compact_of_support_interval
    (fun _ hx ↦ (Ioc_subset_Icc_self (manuscriptWindow_support hx)))
  have hc : Continuous (deriv W) := manuscriptWindow_contDiff.continuous_deriv (by norm_num)
  exact (hc.integrable_of_hasCompactSupport h.deriv).abs

private theorem autocorrelation_integrable_deriv : Integrable (fun u : ℝ ↦ |deriv A u|) := by
  have hc := manuscriptAutocorrelation_contDiff.continuous_deriv (by norm_num)
  exact (hc.integrable_of_hasCompactSupport (compact_of_support_interval manuscriptAutocorrelation_support).deriv).abs

private theorem A_nonneg (u : ℝ) : 0 ≤ A u := integral_nonneg fun t ↦
  mul_nonneg (manuscriptPacket_nonneg t) (manuscriptPacket_nonneg _)

private theorem dyadic_deriv (x : ℝ) :
    deriv manuscriptDyadicWeight x = 2*deriv W x - (1/2)*deriv W (x/2) := by
  have h := ((W_diff x).hasDerivAt.const_mul 2).sub
    ((W_diff (x/2)).hasDerivAt.comp x ((hasDerivAt_id x).div_const 2))
  convert h.deriv using 1
  ring

/-- The two physical dilations multiply the positive-axis variation of the
manuscript window by at most three. -/
theorem manuscriptDyadicVariation_le_window :
    manuscriptDyadicVariation ≤ 3*(∫ y in Ioi (0:ℝ), |deriv manuscriptWindow y|) := by
  let f := fun y : ℝ ↦ |deriv W y|
  let I := Icc (1/2:ℝ) 4
  have hi : Integrable f := window_integrable_deriv
  have hd : Integrable (fun y : ℝ ↦ f (y/2)) := (integrable_comp_div_iff f (by norm_num : (2:ℝ) ≠ 0)).mpr hi
  have hm : I ⊆ Ioi (0:ℝ) := fun z hz ↦ by have := hz.1; change 0 < z; linarith
  have hv : (∫ y in Ioi (0:ℝ), f (y/2)) = 2*∫ y in Ioi (0:ℝ), f y := by
    simpa only [div_eq_mul_inv,one_div,mul_comm (0:ℝ),mul_zero,inv_inv, smul_eq_mul] using
      integral_comp_mul_right_Ioi f 0 (by norm_num : 0 < (2:ℝ)⁻¹)
  calc
    manuscriptDyadicVariation ≤ ∫ y in I, 2*f y + (1/2)*f (y/2) := by
      apply integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) ((hi.const_mul 2).add (hd.const_mul (1/2))).integrableOn
      refine .of_forall fun y ↦ ?_
      change |deriv manuscriptDyadicWeight y| ≤ 2*f y+(1/2)*f (y/2)
      rw [dyadic_deriv]
      simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<1/2),f] using
        abs_sub (2*deriv W y) ((1/2)*deriv W (y/2))
    _ ≤ ∫ y in Ioi (0:ℝ), 2*f y + (1/2)*f (y/2) := by
      exact setIntegral_mono_set ((hi.const_mul 2).add (hd.const_mul (1/2))).integrableOn
        (.of_forall fun _ ↦ add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (mul_nonneg (by norm_num) (abs_nonneg _))) hm.eventuallyLE
    _ = _ := by
      rw [integral_add (hi.const_mul 2).integrableOn (hd.const_mul (1/2)).integrableOn,integral_const_mul,
        integral_const_mul,hv]
      ring

private theorem exp_pullback (u : ℝ) :
    Real.exp u * |deriv W (Real.exp u)| =
      Real.exp (-u/2) * |deriv A u - A u/2| := by
  have heq : (fun t : ℝ ↦ W (Real.exp t)) = (fun t : ℝ ↦ Real.exp (-t/2)*A t) := by
    ext t
    simp [W,manuscriptWindow,logPacketWindow,Real.exp_pos]
  have hd := (W_diff (Real.exp u)).hasDerivAt.comp u (Real.hasDerivAt_exp u)
  change HasDerivAt (fun t : ℝ ↦ W (Real.exp t)) _ u at hd
  rw [heq] at hd
  have hd' := ((((hasDerivAt_id u).neg.div_const 2).exp).mul (A_diff u).hasDerivAt)
  have hc : deriv W (Real.exp u)*Real.exp u = Real.exp (-u/2)*(deriv A u-A u/2) := by
    convert hd.unique hd' using 1
    dsimp
    ring
  calc
    _ = |deriv W (Real.exp u)*Real.exp u| := by rw [abs_mul,abs_of_pos (Real.exp_pos u),mul_comm]
    _ = _ := by rw [hc,abs_mul,abs_of_pos (Real.exp_pos _)]

/-- The exponential change of physical scale costs at most exp(1/4) on the
logarithmic support. Differentiating its tilt contributes half the mass. -/
theorem manuscriptWindow_variation_le_log :
    (∫ y in Ioi (0:ℝ), |deriv manuscriptWindow y|) ≤ Real.exp (1/4) *
      ((∫ u : ℝ, |deriv manuscriptAutocorrelation u|) + (∫ u : ℝ, manuscriptAutocorrelation u)/2) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ |deriv W y|)
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  have hiA : Integrable A := manuscriptAutocorrelation_continuous.integrable_of_hasCompactSupport
    (compact_of_support_interval manuscriptAutocorrelation_support)
  have hi := autocorrelation_integrable_deriv.add (hiA.div_const 2)
  have hpoint (u : ℝ) : Real.exp (-u/2) * |deriv A u - A u/2| ≤
      Real.exp (1/4) * (|deriv A u| + A u/2) := by
    by_cases hu : u ∈ Icc (-1/2:ℝ) (1/2)
    · have he : Real.exp (-u/2) ≤ Real.exp (1/4) := Real.exp_le_exp.mpr (by linarith [hu.1])
      have hd := abs_sub (deriv A u) (A u/2)
      rw [abs_of_nonneg (show 0 ≤ A u/2 from div_nonneg (A_nonneg u) (by norm_num))] at hd
      exact mul_le_mul he hd (abs_nonneg _) (Real.exp_pos _).le
    · have hA : A u = 0 := Function.notMem_support.mp fun hh ↦ hu (manuscriptAutocorrelation_support hh)
      have had : deriv A u = 0 := Function.notMem_support.mp fun hh ↦ hu
        ((closure_minimal manuscriptAutocorrelation_support isClosed_Icc) (support_deriv_subset hh))
      simp [hA,had]
  calc
    _ = ∫ u : ℝ, Real.exp (-u/2) * |deriv A u-A u/2| := by
      rw [h]
      apply integral_congr_ae
      exact .of_forall fun u ↦ by
        change |Real.exp u| * |deriv W (Real.exp u)| = _
        rw [abs_of_pos (Real.exp_pos _),exp_pullback u]
    _ ≤ ∫ u : ℝ, Real.exp (1/4) * (|deriv A u|+A u/2) :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
        (hi.const_mul _) (.of_forall hpoint)
    _ = _ := by rw [integral_const_mul,integral_add autocorrelation_integrable_deriv (hiA.div_const 2),
        integral_div]

private theorem exp_quarter_lt : Real.exp (1/4) < 1.28403 := by
  have he : Real.exp (1/4)^4 = Real.exp 1 := by rw [←Real.exp_nat_mul]; norm_num
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.28403) h 4
  rw [he] at hh
  linarith [Real.exp_one_lt_d9]

/-- The actual smooth packet has a numerical finite variation bound. -/
theorem manuscriptDyadicVariation_le : manuscriptDyadicVariation ≤ 252.312 := by
  have h := manuscriptWindow_variation_le_log
  rw [manuscriptAutocorrelation_integral] at h
  calc
    _ ≤ 3 * (Real.exp (1/4) * ((∫ u : ℝ, |deriv A u|) + 1/2)) :=
      manuscriptDyadicVariation_le_window.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    _ ≤ 3*(1.28403*(65+1/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul exp_quarter_lt.le
        (add_le_add manuscriptAutocorrelation_deriv_L1_le le_rfl)
        (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by norm_num)) (by norm_num)) (by norm_num)
    _ ≤ _ := by norm_num

/-- The explicit local theta estimate implies a numerical bound for the finite
compact sum throughout the stated finite interval. -/
theorem manuscriptCompact_finite_range_lt_2092_of_theta
    (hθ : ∀ t : ℝ, 1 ≤ t → t ≤ 4*10^13 → |splitTheta t - t/2| ≤ 2.072*Real.sqrt t)
    {x : ℝ} (hx : 4 ≤ x) (hx' : x ≤ 10^13) : ‖manuscriptCompactPrimeSum x‖ < 2092 := by
  linarith [manuscript_compact_finite_range_of_theta hθ hx hx',manuscriptDyadicVariation_le]

/-- Specialization of the global logarithmic theta error to the explicit
variation bound for this packet. -/
theorem manuscriptCompact_log_saving_explicit_of_theta
    (hθ : ∀ t : ℝ, 10^6 ≤ t → |splitTheta t-t/2| ≤ 0.024*t/Real.log t)
    {x : ℝ} (hx : 2*10^6 ≤ x) :
    ‖manuscriptCompactPrimeSum x‖ ≤ 48.444*Real.sqrt x/Real.log (x/2) + 1/(4096*Real.sqrt x) := by
  have hc : 0.192*manuscriptDyadicVariation ≤ 48.444 := by linarith [manuscriptDyadicVariation_le]
  apply (manuscript_compact_log_saving_of_theta hθ hx).trans
  have hl : 0 ≤ Real.log (x/2) := Real.log_nonneg (by linarith)
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) hl) le_rfl

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.manuscriptDyadicVariation_le_window
#print axioms CompactDualSpectrum.FloorIteration.manuscriptWindow_variation_le_log
#print axioms CompactDualSpectrum.FloorIteration.manuscriptDyadicVariation_le
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompact_finite_range_lt_2092_of_theta
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompact_log_saving_explicit_of_theta
