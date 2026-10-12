import Drk.Papers.NoFreeParameters.OctonionicCubicEndpointReproduction
import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpointMeasure

/-!
No positive closed-ball sampling measure reproduces the literal octonionic
cubic inverse kernel. All eight axis probes enter full-valued, parenthesized
binary octonion products before any scalar readout is taken. The origin
product supplies mass one; actual finite section norms and a calculated
uniform bound supply the limiting first-section moments three. Their sum is
16 times the radius squared, forcing mean radius squared 3/2 on the unit ball.

The shared quaternionic import supplies only a real parameter sequence and
its rational moment limit. This theorem makes no quaternionic restriction on
the sampling labels, no assumption of jet norms, and no use of associativity.
It excludes this particular kernel/point-pairing measure construction, not
all octonionic realizations of the reproductive datum.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Drk.FPL.OctonionicCubicEndpointMeasure
open QuaternionicHardyEndpointMeasure (parameter parameter_pos parameter_le_half
  parameter_tendsto moment moment_tendsto)
open OctonionicBoundaryObstruction OctonionicCubicEndpoint
  OctonionicCubicEndpointReproduction

private theorem dominated_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℝ) (f : X → ℝ)
    (hI0 : Integrable (fun _ : X => (1 : ℝ)) μ)
    (hI : ∀ n, Integrable (F n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ 43264)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hval : ∀ n, (∫ x, F n x ∂μ) = moment (parameter n)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = 3 := by
  have hb : Integrable (fun _ : X => (43264 : ℝ)) μ := by
    simpa using hI0.const_mul 43264
  have hm : ∀ n, AEStronglyMeasurable (F n) μ := fun n => (hI n).aestronglyMeasurable
  have hb' : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ 43264 :=
    hbound
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall hlim
  have hi : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop hm hl,
      hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hb' hl⟩
  refine ⟨hi, ?_⟩
  have hd := tendsto_integral_of_dominated_convergence (fun _ => (43264 : ℝ)) hm hb hb' hl
  have he : (fun n => ∫ x, F n x ∂μ) = fun n => moment (parameter n) := funext hval
  rw [he] at hd
  exact tendsto_nhds_unique hd moment_tendsto

/-- Eight actual first-section moments determine the incompatible radius
moment. This is only a real integration identity, with no geometry assumed. -/
-- Review role: BRIDGE | OctonionicCubicEndpointMeasure.radius_moment_of_eight_sections
theorem radius_moment_of_eight_sections
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : X → ℝ) (F : Fin 8 → X → ℝ)
    (hI : ∀ a, Integrable (F a) μ)
    (hR : ∀ a, (∫ x, F a x ∂μ) = 3)
    (hsum : ∀ x, ∑ a, F a x = 16 * R x) :
    Integrable R μ ∧ (∫ x, R x ∂μ) = 3 / 2 := by
  have heq : R = fun x => (1 / 16 : ℝ) * ∑ a, F a x := by
    funext x
    rw [hsum]
    ring
  have hIsum : Integrable (fun x => ∑ a, F a x) μ :=
    integrable_finset_sum _ (fun a _ => hI a)
  constructor
  · rw [heq]; exact hIsum.const_mul _
  · rw [heq, integral_const_mul, integral_finset_sum _ (fun a _ => hI a)]
    simp only [hR]
    norm_num

private theorem probe_inside (a : Fin 8) (n : ℕ) (i : Fin 2) :
    normSq (probe a (parameter n) i) < 1 := by
  fin_cases i
  · simp [probe, normSq, OctonionicBoundaryObstruction.gram]
  · change normSq (marker a (parameter n)) < 1
    rw [marker_normSq]
    have hp := parameter_pos n
    have hb := parameter_le_half n
    nlinarith

/-- Actual reproduction would force mean radius squared 3/2. The
closed-ball premise is used for dominated convergence, not imposed on the
independently derived moment. -/
-- Review role: MAIN | OctonionicCubicEndpointMeasure.reproduction_forces_radius_moment
theorem reproduction_forces_radius_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hball : ∀ᵐ x ∂μ, normSq (label x) ≤ 1)
    (hInt : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      Integrable (fun x => octMul (kernel p (label x)) (kernel (label x) w)) μ)
    (hrep : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      (∫ x, octMul (kernel p (label x)) (kernel (label x) w) ∂μ) = kernel p w) :
    Integrable (fun x => normSq (label x)) μ ∧
      (∫ x, normSq (label x) ∂μ) = 3 / 2 := by
  have h0 : normSq (0 : Horizontal) < 1 := by simp [normSq, gram]
  obtain ⟨hI0, hR0⟩ := mass_of_origin μ label (hInt 0 0 h0 h0) (hrep 0 0 h0 h0)
  have hfinite (a : Fin 8) (n : ℕ) :
      Integrable (fun x => normSq (sectionDifference a (parameter n) (label x))) μ ∧
      (∫ x, normSq (sectionDifference a (parameter n) (label x)) ∂μ) =
        moment (parameter n) := by
    apply section_difference_norm_integral μ label a (parameter n)
      (ne_of_gt (parameter_pos n))
    · rw [abs_of_pos (parameter_pos n)]
      exact lt_of_le_of_lt (parameter_le_half n) (by norm_num)
    · intro i j
      exact hInt _ _ (probe_inside a n i) (probe_inside a n j)
    · intro i j
      exact hrep _ _ (probe_inside a n i) (probe_inside a n j)
  have hfirst (a : Fin 8) :
      Integrable (fun x => normSq (firstSection a (label x))) μ ∧
      (∫ x, normSq (firstSection a (label x)) ∂μ) = 3 := by
    apply dominated_moment μ
      (fun n x => normSq (sectionDifference a (parameter n) (label x)))
      (fun x => normSq (firstSection a (label x))) hI0
    · exact fun n => (hfinite a n).1
    · intro n
      filter_upwards [hball] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (normSq_nonneg _)]
      exact sectionDifference_normSq_le a (parameter n) (label x) hx
        (ne_of_gt (parameter_pos n))
        (by rw [abs_of_pos (parameter_pos n)]; exact parameter_le_half n)
    · intro x
      exact sectionDifference_normSq_tendsto a (label x) parameter parameter_tendsto
        (Eventually.of_forall (fun n => ne_of_gt (parameter_pos n)))
    · exact fun n => (hfinite a n).2
  exact radius_moment_of_eight_sections μ (fun x => normSq (label x))
    (fun a x => normSq (firstSection a (label x)))
    (fun a => (hfirst a).1) (fun a => (hfirst a).2)
    (fun x => sum_firstSection_normSq (label x))

/-- No positive sampling measure supported even on the CLOSED ball can
reproduce this full-valued cubic kernel by its own pointwise pairing. -/
-- Review role: MAIN | OctonionicCubicEndpointMeasure.no_closed_ball_reproducing_measure
theorem no_closed_ball_reproducing_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hball : ∀ᵐ x ∂μ, normSq (label x) ≤ 1)
    (hInt : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      Integrable (fun x => octMul (kernel p (label x)) (kernel (label x) w)) μ)
    (hrep : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      (∫ x, octMul (kernel p (label x)) (kernel (label x) w) ∂μ) = kernel p w) : False := by
  have h0 : normSq (0 : Horizontal) < 1 := by simp [normSq, gram]
  obtain ⟨hI0, hR0⟩ := mass_of_origin μ label (hInt 0 0 h0 h0) (hrep 0 0 h0 h0)
  obtain ⟨hIR, hR⟩ := reproduction_forces_radius_moment μ label hball hInt hrep
  have hle := integral_mono_ae hIR hI0 hball
  rw [hR, hR0] at hle
  norm_num at hle

end Drk.FPL.OctonionicCubicEndpointMeasure
