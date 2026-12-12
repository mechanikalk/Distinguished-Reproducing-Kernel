import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpointReproduction
import Mathlib.Tactic

/-!
Exact reproduction of the literal quaternionic cubic endpoint kernel forces
any positive sampling measure on the closed ball to be supported on its
boundary. The proof takes limits of ACTUAL finite two-section norms, whose
integrals are supplied by the same full quaternionic reproducing products.
It does not assume norms of spatial jets or differentiate under an integral.

The origin product supplies finite mass. A calculated uniform bound supplies
dominated convergence. Neither a priori label measurability nor an independent
sampling metric is assumed. This excludes interior-supported reproduction of
this explicit kernel, not boundary sampling, other kernels, or all H/O
realizations of the full reproductive datum.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Drk.FPL.QuaternionicHardyEndpointMeasure

-- Review role: SUPPORT | QuaternionicHardyEndpointMeasure.parameter
def parameter (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

-- Review role: SUPPORT | QuaternionicHardyEndpointMeasure.parameter_pos
theorem parameter_pos (n : ℕ) : 0 < parameter n := by
  unfold parameter
  positivity

-- Review role: SUPPORT | QuaternionicHardyEndpointMeasure.parameter_le_half
theorem parameter_le_half (n : ℕ) : parameter n ≤ 1 / 2 := by
  unfold parameter
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

-- Review role: SUPPORT | QuaternionicHardyEndpointMeasure.parameter_tendsto
theorem parameter_tendsto : Tendsto parameter atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 2).2
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

-- Review role: SUPPORT | QuaternionicHardyEndpointMeasure.moment
def moment (t : ℝ) : ℝ := (3 - 3 * t^2 + t^4) / (1 - t^2)^3

-- Review role: SUPPORT | QuaternionicHardyEndpointMeasure.moment_tendsto
theorem moment_tendsto : Tendsto (fun n => moment (parameter n)) atTop (𝓝 3) := by
  have hc : ContinuousAt moment 0 := by unfold moment; fun_prop (disch := norm_num)
  have h := hc.tendsto.comp parameter_tendsto
  simpa [moment] using h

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

private theorem boundary_from_four_moments
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : X → ℝ) (F : Fin 4 → X → ℝ)
    (hI0 : Integrable (fun _ : X => (1 : ℝ)) μ)
    (hR0 : (∫ _ : X, (1 : ℝ) ∂μ) = 1)
    (hI : ∀ a, Integrable (F a) μ)
    (hR : ∀ a, (∫ x, F a x ∂μ) = 3)
    (hsum : ∀ x, ∑ a, F a x = 12 * R x)
    (hball : ∀ᵐ x ∂μ, R x ≤ 1) :
    Integrable R μ ∧ (∫ x, R x ∂μ) = 1 ∧ (∀ᵐ x ∂μ, R x = 1) := by
  have heq : R = fun x => (1 / 12 : ℝ) * ∑ a, F a x := by
    funext x
    rw [hsum]
    ring
  have hIsum : Integrable (fun x => ∑ a, F a x) μ :=
    integrable_finset_sum _ (fun a _ => hI a)
  have hIR : Integrable R μ := by rw [heq]; exact hIsum.const_mul _
  have hRR : (∫ x, R x ∂μ) = 1 := by
    rw [heq, integral_const_mul, integral_finset_sum _ (fun a _ => hI a)]
    simp only [hR]
    norm_num
  have hzero : (∫ x, (1 : ℝ) - R x ∂μ) = 0 := by
    rw [integral_sub hI0 hIR, hR0, hRR]
    norm_num
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hball.mono (fun _ hx => sub_nonneg.mpr hx))
    (hI0.sub hIR)).mp hzero
  refine ⟨hIR, hRR, ?_⟩
  filter_upwards [hz] with x hx
  change 1 - R x = 0 at hx
  linarith



open Quaternion QuaternionicHardyEndpoint QuaternionicHardyEndpointReproduction

private theorem probe_inside (a : Fin 4) (n : ℕ) (i : Fin 2) :
    normSq (probe a (parameter n) i) < 1 := by
  fin_cases i
  · simp [probe]
  · change normSq (marker a (parameter n)) < 1
    rw [marker_normSq]
    have hp := parameter_pos n
    have hb := parameter_le_half n
    nlinarith

/-- The exact same full-valued kernel supplies both the limiting section
moments and the probability normalization. It forces all sampling onto the
unit sphere; no boundary reproducing model is rejected by this theorem. -/
-- Review role: MAIN | QuaternionicHardyEndpointMeasure.reproduction_forces_boundary
theorem reproduction_forces_boundary
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hball : ∀ᵐ x ∂μ, normSq (label x) ≤ 1)
    (hInt : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      Integrable (fun x => kernel p (label x) * kernel (label x) w) μ)
    (hrep : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      (∫ x, kernel p (label x) * kernel (label x) w ∂μ) = kernel p w) :
    Integrable (fun x => normSq (label x)) μ ∧
      (∫ x, normSq (label x) ∂μ) = 1 ∧
      (∀ᵐ x ∂μ, normSq (label x) = 1) := by
  have h0 : normSq (0 : ℍ) < 1 := by norm_num
  obtain ⟨hI0, hR0⟩ := mass_of_origin μ label (hInt 0 0 h0 h0) (hrep 0 0 h0 h0)
  have hfinite (a : Fin 4) (n : ℕ) :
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
  have hfirst (a : Fin 4) :
      Integrable (fun x => normSq (firstSection a (label x))) μ ∧
      (∫ x, normSq (firstSection a (label x)) ∂μ) = 3 := by
    apply dominated_moment μ
      (fun n x => normSq (sectionDifference a (parameter n) (label x)))
      (fun x => normSq (firstSection a (label x))) hI0
    · exact fun n => (hfinite a n).1
    · intro n
      filter_upwards [hball] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg Quaternion.normSq_nonneg]
      exact sectionDifference_normSq_le a (parameter n) (label x) hx
        (ne_of_gt (parameter_pos n))
        (by rw [abs_of_pos (parameter_pos n)]; exact parameter_le_half n)
    · intro x
      exact sectionDifference_normSq_tendsto a (label x) parameter parameter_tendsto
        (Eventually.of_forall (fun n => ne_of_gt (parameter_pos n)))
    · exact fun n => (hfinite a n).2
  exact boundary_from_four_moments μ (fun x => normSq (label x))
    (fun a x => normSq (firstSection a (label x))) hI0 hR0
    (fun a => (hfirst a).1) (fun a => (hfirst a).2)
    (fun x => sum_firstSection_normSq (label x)) hball

/-- A positive measure supported in the OPEN ball cannot reproduce the
literal endpoint kernel. No invariant-density or radial-measure premise
is needed: only the products already required for exact reproduction. -/
-- Review role: MAIN | QuaternionicHardyEndpointMeasure.no_interior_reproducing_measure
theorem no_interior_reproducing_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hball : ∀ᵐ x ∂μ, normSq (label x) < 1)
    (hInt : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      Integrable (fun x => kernel p (label x) * kernel (label x) w) μ)
    (hrep : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      (∫ x, kernel p (label x) * kernel (label x) w ∂μ) = kernel p w) : False := by
  have hs := (reproduction_forces_boundary μ label
    (hball.mono (fun _ hx => le_of_lt hx)) hInt hrep).2.2
  have h0 : normSq (0 : ℍ) < 1 := by norm_num
  have hm := (mass_of_origin μ label (hInt 0 0 h0 h0) (hrep 0 0 h0 h0)).2
  have heq : (fun _ : X => (1 : ℝ)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hs, hball] with x hx hi
    exact (lt_irrefl (1 : ℝ) (hx ▸ hi)).elim
  have hz : (∫ _ : X, (1 : ℝ) ∂μ) = 0 := by
    rw [integral_congr_ae heq, integral_zero]
  linarith

end Drk.FPL.QuaternionicHardyEndpointMeasure
