import ManuscriptCompactModes
import ManuscriptCompactMainTerm

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace CompactDualSpectrum.FloorIteration

private def transitionWidth (n : ℕ) : ℝ := (1/4)*(1/2)^n

private theorem width_pos (n : ℕ) : 0 < transitionWidth n := by unfold transitionWidth; positivity

private theorem width_le (n : ℕ) : transitionWidth n ≤ 1/4 := by
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := n)
  dsimp [transitionWidth]
  linarith

private theorem width_zero : Tendsto transitionWidth atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ (1/4:ℝ)*(1/2)^n) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul (1/4:ℝ)

/-- The lower and upper bump functions attain one on concentric intervals.
Their transition widths shrink to zero at the two endpoints of the shell. -/
private def shellBump (upper : Bool) (n : ℕ) : ContDiffBump (9/4 : ℝ) where
  rIn := if upper then 7/4 else 7/4 - transitionWidth n
  rOut := if upper then 7/4 + transitionWidth n else 7/4
  rIn_pos := by cases upper <;> simp; linarith [width_le n]
  rIn_lt_rOut := by cases upper <;> simp [width_pos n]

private def smoothShell (upper : Bool) (n : ℕ) (t : ℝ) : ℝ :=
  shellBump upper n t * (Real.sqrt t)⁻¹

private abbrev sharpShell : ℝ → ℝ :=
  (Icc (1/2 : ℝ) 4).indicator (fun t : ℝ ↦ (Real.sqrt t)⁻¹)

private theorem smoothShell_support (b : Bool) (n : ℕ) :
    tsupport (smoothShell b n) ⊆ Icc (1/4 : ℝ) 5 := by
  intro t ht
  have h : t ∈ tsupport (shellBump b n) := tsupport_mul_subset_left ht
  rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at h
  have hrad : (shellBump b n).rOut ≤ 2 := by
    cases b <;> simp [shellBump] <;> linarith [width_le n]
  have ha := abs_le.mp (h.trans hrad)
  constructor <;> linarith [ha.1, ha.2]

private theorem smoothShell_contDiff (b : Bool) (n : ℕ) : ContDiff ℝ ∞ (smoothShell b n) := by
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  by_cases ht : t ∈ tsupport (smoothShell b n)
  · have ht0 : 0 < t := by linarith [(smoothShell_support b n ht).1]
    exact (shellBump b n).contDiffAt.mul
      ((Real.contDiffAt_sqrt ht0.ne').inv (Real.sqrt_pos.mpr ht0).ne')
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp ht)

private theorem shell_order (n : ℕ) (t : ℝ) :
    smoothShell false n t ≤ sharpShell t ∧ sharpShell t ≤ smoothShell true n t := by
  have hmem : t ∈ Icc (1/2:ℝ) 4 ↔ |t-9/4| ≤ 7/4 := by
    rw [abs_le, mem_Icc]; constructor <;> rintro ⟨h,l⟩ <;> constructor <;> linarith
  by_cases h : t ∈ Icc (1/2 : ℝ) 4
  · have h₁ : shellBump true n t = 1 := (shellBump true n).one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq,shellBump] using hmem.mp h)
    simp only [sharpShell, indicator_of_mem h, smoothShell, h₁, one_mul, le_refl, and_true]
    exact mul_le_of_le_one_left (by positivity) (shellBump false n).le_one
  · have h₀ : shellBump false n t = 0 := (shellBump false n).zero_of_le_dist
      (by simpa [Real.dist_eq,shellBump] using le_of_lt (lt_of_not_ge (fun l ↦ h (hmem.mpr l))))
    simp only [sharpShell,indicator_of_notMem h,smoothShell,h₀,zero_mul,le_refl,true_and]
    exact mul_nonneg (shellBump true n).nonneg (by positivity)

private theorem smoothShell_pointwise (b : Bool) {t : ℝ} (h₁ : t ≠ 1/2) (h₂ : t ≠ 4) :
    Tendsto (fun n ↦ smoothShell b n t) atTop (𝓝 (sharpShell t)) := by
  apply tendsto_const_nhds.congr'
  by_cases hm : t ∈ Icc (1/2:ℝ) 4
  · have ha : |t-9/4| < 7/4 := by
      rw [abs_lt]; constructor <;> linarith [lt_of_le_of_ne hm.1 h₁.symm, lt_of_le_of_ne hm.2 h₂]
    filter_upwards [width_zero.eventually_lt_const (show 0 < 7/4-|t-9/4| by linarith)] with n hn
    have hh : shellBump b n t = 1 := by
      apply (shellBump b n).one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq]
      cases b <;> simp [shellBump] <;> linarith
    simp only [sharpShell, indicator_of_mem hm, smoothShell, hh, one_mul]
  · have ha : 7/4 < |t-9/4| := by
      by_contra! h
      obtain ⟨hl,hr⟩ := abs_le.mp h
      exact hm ⟨by linarith,by linarith⟩
    filter_upwards [width_zero.eventually_lt_const (show 0 < |t-9/4|-7/4 by linarith)] with n hn
    have hh : shellBump b n t = 0 := by
      apply (shellBump b n).zero_of_le_dist
      rw [Real.dist_eq]
      cases b <;> simp [shellBump] <;> linarith
    simp only [sharpShell, indicator_of_notMem hm, smoothShell, hh, zero_mul]

private theorem smoothShell_integral (b : Bool) :
    Tendsto (fun n ↦ ∫ t in Ioi (0:ℝ), smoothShell b n t) atTop (𝓝 (4-Real.sqrt 2)) := by
  let S : Set ℝ := Icc (1/4) 5
  have hbound : Integrable (S.indicator (fun _ : ℝ ↦ (2:ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact (continuous_const : Continuous (fun _ : ℝ ↦ (2:ℝ))).integrableOn_Icc
  have hh := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (f := sharpShell) (S.indicator (fun _ : ℝ ↦ (2:ℝ)))
    (fun n ↦ (smoothShell_contDiff b n).continuous.aestronglyMeasurable) hbound.integrableOn
    (fun n ↦ ae_of_all _ (fun t ↦ ?_)) (ae_restrict_of_ae ?_)
  · simpa only [sharpShell,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc (1/2:ℝ) 4 ⊆ Ioi 0 from fun t ht ↦ by
        change 0<t; linarith [ht.1]),manuscriptShell_inv_sqrt_mass] using hh
  · by_cases ht : t ∈ S
    · rw [indicator_of_mem ht, smoothShell, Real.norm_of_nonneg (mul_nonneg (shellBump b n).nonneg (by positivity))]
      have ht0 : (1/2:ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith [ht.1])
      have hi : (Real.sqrt t)⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ (by linarith)]; linarith
      exact (mul_le_of_le_one_left (by positivity) (shellBump b n).le_one).trans hi
    · rw [indicator_of_notMem ht,image_eq_zero_of_notMem_tsupport (fun h ↦ ht (smoothShell_support b n h)),
        norm_zero]
  · filter_upwards [Measure.ae_ne volume (1/2:ℝ), Measure.ae_ne volume (4:ℝ)] with t ht ht'
    exact smoothShell_pointwise b ht ht'

private theorem shell_summable {g : ℝ → ℝ} (hg : Function.support g ⊆ Icc (1/4:ℝ) 5)
    {x : ℝ} (hx : 0 < x) : Summable (fun n : ℕ ↦ manuscriptSplitLog n * g (n/x)) := by
  apply summable_of_ne_finset_zero (s := Finset.range (⌊5*x⌋₊ + 1))
  intro n hn
  suffices g (n/x) = 0 by rw [this,mul_zero]
  by_contra h
  have hN := Nat.le_floor ((div_le_iff₀ hx).mp (hg h).2)
  exact hn (Finset.mem_range.mpr (by omega))

private theorem smoothShell_count (b : Bool) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (∑' j : ℕ, manuscriptSplitLog j * smoothShell b n (j/x))/x) atTop
      (𝓝 ((1/2)* ∫ t in Ioi (0:ℝ), smoothShell b n t)) := by
  apply WienerIkehara.tendsto_sum_div_smooth_real manuscriptSplitLog_wiener (smoothShell_contDiff b n)
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (smoothShell_support b n)
  · intro t ht
    change 0 < t
    linarith [(smoothShell_support b n ht).1]

/-- The sharp physical shell retains its endpoints in each arithmetic sum.
Positivity places that sum between smooth tests with the same limiting mass. -/
theorem tendsto_manuscriptSplitLog_sqrt_shell :
    Tendsto (fun x : ℝ ↦ (∑' n : ℕ, manuscriptSplitLog n *
      (Icc (1/2:ℝ) 4).indicator (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (n/x)) / x) atTop
      (𝓝 ((1/2) * (4 - Real.sqrt 2))) := by
  have hs : Function.support sharpShell ⊆ Icc (1/4:ℝ) 5 := by
    intro t ht
    have h := support_indicator_subset (f := fun t : ℝ ↦ (Real.sqrt t)⁻¹) ht
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hb (b : Bool) (n : ℕ) : Function.support (smoothShell b n) ⊆ Icc (1/4:ℝ) 5 :=
    (subset_tsupport _).trans (smoothShell_support b n)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨n,hn⟩ := (((smoothShell_integral false).const_mul (1/2:ℝ)).eventually (Ioi_mem_nhds hc)).exists
    filter_upwards [(smoothShell_count false n).eventually (Ioi_mem_nhds hn), eventually_gt_atTop (0:ℝ)] with x h hx
    apply h.trans_le
    apply div_le_div_of_nonneg_right _ hx.le
    exact (shell_summable (hb false n) hx).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (shell_order n (j/x)).1 (manuscriptSplitLog_wiener.nonneg j)) (shell_summable hs hx)
  · intro c hc
    obtain ⟨n,hn⟩ := (((smoothShell_integral true).const_mul (1/2:ℝ)).eventually_lt_const hc).exists
    filter_upwards [(smoothShell_count true n).eventually_lt_const hn, eventually_gt_atTop (0:ℝ)] with x h hx
    apply lt_of_le_of_lt _ h
    apply div_le_div_of_nonneg_right _ hx.le
    exact (shell_summable hs hx).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (shell_order n (j/x)).2 (manuscriptSplitLog_wiener.nonneg j)) (shell_summable (hb true n) hx)

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptSplitLog_sqrt_shell
