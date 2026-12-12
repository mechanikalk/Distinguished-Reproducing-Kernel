import FloorIteration
import FloorPoleDetection

open Filter Set MeasureTheory Asymptotics
open scoped Topology

noncomputable section
namespace CompactDualSpectrum.FloorIteration

private theorem window_continuousAt {W : ℝ → ℂ} (hW : Continuous W) {a b y : ℝ}
    (hsupp : Function.support W ⊆ Icc a b) (hb : 0 < b) (hy : 0 < y) (c : ℕ → ℂ) :
    ContinuousAt (normWindowSum c W) y := by
  obtain ⟨N, hN⟩ := exists_nat_ge (b*(y+1))
  let P := fun t : ℝ ↦ ∑ n ∈ Finset.range (N+1), c n * W (n/t)
  have hP : ContinuousAt P y := by
    dsimp only [P]
    fun_prop (disch := exact hy.ne')
  apply hP.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hy (lt_add_one y)] with t ht
  apply tsum_eq_sum
  intro n hn
  by_cases hz : W (n/t) = 0
  · rw [hz, mul_zero]
  · have hnt := (div_le_iff₀ ht.1).mp (hsupp hz).2
    have hle := hnt.trans ((mul_le_mul_of_nonneg_left ht.2.le hb.le).trans hN)
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hle)))).elim

private theorem window_vanishes_below_first_norm {W : ℝ → ℂ} {a b y : ℝ}
    (hsupp : Function.support W ⊆ Icc a b) (hb : 0 < b) (hy : 0 < y) (hyb : y < 1/b) :
    normWindowSum gaussianWindowCoeff W y = 0 := by
  have hz (n : ℕ) : gaussianWindowCoeff n * W (n/y) = 0 := by
    rcases eq_or_ne n 0 with rfl | h
    · simp [gaussianWindowCoeff, gaussianMangoldt]
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      by_cases hW : W (n/y) = 0
      · rw [hW, mul_zero]
      · have hlo := (div_le_iff₀ hy).mp (hsupp hW).2
        have hhi := (lt_div_iff₀ hb).mp hyb
        linarith [mul_comm y b]
  simp [normWindowSum, hz]

/-- A growth bound on the actual dyadic Gaussian prime sum gives a holomorphic
Mellin integral to its right. Compact support of W makes the sum locally
finite for positive scales and zero in a neighborhood of the origin. -/
theorem analyticOnNhd_gaussianDifference_mellin {W : ℝ → ℂ} (hW : Continuous W)
    {a b α : ℝ} (hb : 0 < b) (hsupp : Function.support W ⊆ Icc a b)
    (hgrowth : gaussianDifference W =O[atTop] fun x : ℝ ↦ x ^ α) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ mellin (gaussianDifference W) (-s)) {s | α < s.re} := by
  have hcont : ContinuousOn (gaussianDifference W) (Ioi 0) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have ht' : 0 < 2*t := by have : 0 < t := ht; positivity
    exact (continuousAt_const.mul (window_continuousAt hW hsupp hb ht gaussianWindowCoeff)).sub
      ((window_continuousAt hW hsupp hb ht' gaussianWindowCoeff).comp
        (continuousAt_const.mul continuousAt_id))
  have hz : ∀ᶠ y in 𝓝[>] (0:ℝ), gaussianDifference W y = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (1/b)/2)] with y hy
    change 2 * normWindowSum gaussianWindowCoeff W y -
      normWindowSum gaussianWindowCoeff W (2*y) = 0
    rw [window_vanishes_below_first_norm hsupp hb hy.1 (by linarith [hy.1, hy.2]),
      window_vanishes_below_first_norm hsupp hb (by have := hy.1; positivity)
        (by linarith [hy.2]), mul_zero, sub_self]
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have htop : gaussianDifference W =O[atTop] fun x : ℝ ↦ x ^ (-(-α)) := by simpa using hgrowth
  have hbot : gaussianDifference W =O[𝓝[>] (0:ℝ)] fun x : ℝ ↦ x ^ (-((-s).re-1)) := by
    apply IsBigO.of_bound 0
    filter_upwards [hz] with y hy
    simp [hy]
  have hD := mellin_differentiableAt_of_isBigO_rpow
    (hcont.locallyIntegrableOn measurableSet_Ioi) htop
    (show (-s).re < -α by simpa using hs) hbot (by linarith : (-s).re-1 < (-s).re)
  exact (hD.comp s differentiable_neg.differentiableAt).differentiableWithinAt

/-- An actual Gaussian strip zero with real part greater than α produces
arbitrarily late excursions in magnitude of the actual prime-power difference
for any compact positive-annulus packet detecting that zero. -/
theorem gaussian_zero_forces_late_excursion {W : ℝ → ℂ} (hW : Continuous W)
    {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) (hsupp : Function.support W ⊆ Icc a b)
    {ρ : ℂ} (hρ : GaussianStripZero ρ) (hα : α < ρ.re) (hne : mellin W ρ ≠ 0)
    (C X : ℝ) : ∃ x : ℝ, max 4 X < x ∧ C*x^α < ‖gaussianDifference W x‖ := by
  by_contra! h
  have hg : gaussianDifference W =O[atTop] fun x : ℝ ↦ x^α := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_gt_atTop (max 4 X)] with x hx
    have hxpos : 0 < x := lt_trans (by norm_num : (0:ℝ) < 4) ((le_max_left 4 X).trans_lt hx)
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxpos α)] using h x hx
  exact gaussian_zero_forbids_dyadic_continuation_of_strip hα hρ.2.1 hρ.2.2
    (differentiable_mellin_of_compact_annulus ha hW.continuousOn hsupp) hne
    (analyticOnNhd_gaussianDifference_mellin hW hb hsupp hg)
    (fun s hs ↦ gaussian_dyadic_window_mellin W ha hW.continuousOn hsupp hs)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.analyticOnNhd_gaussianDifference_mellin
#print axioms CompactDualSpectrum.FloorIteration.gaussian_zero_forces_late_excursion
