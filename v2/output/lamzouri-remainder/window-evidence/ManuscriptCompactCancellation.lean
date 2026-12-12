import SignedSplitScaleAverage
import ManuscriptCompactTailRate
import ManuscriptTorusRecursion

noncomputable section
open Filter Finset CompactDualHeight
open scoped Topology

namespace CompactDualSpectrum.FloorIteration

private theorem manuscript_signed_chebyshev {x : ℝ} (hx : 0 < x) :
    |splitDifference manuscriptWindow x| ≤ 256 * Real.log 4 * x := by
  have hw (u : ℝ) := And.intro (manuscriptWindow_nonneg u) (manuscriptWindow_le_thirtyTwo u)
  have hp {y : ℝ} (hy : 0 < y) : 0 ≤ splitWindow manuscriptWindow y ∧
      splitWindow manuscriptWindow y ≤ 128 * Real.log 4 * y := by
    have h := splitWindow_normalized_bounds manuscriptWindow (by norm_num : (0:ℝ) ≤ 32) hw hy
    constructor
    · have hl := (le_div_iff₀ hy).mp h.1
      simpa using hl
    · linarith [(div_le_iff₀ hy).mp h.2]
  rw [splitDifference_eq _ manuscriptWindow_support hx, abs_le]
  obtain ⟨h1,h2⟩ := hp hx
  obtain ⟨h3,h4⟩ := hp (by positivity : 0 < 2*x)
  constructor <;> linarith

/-- An explicit envelope for the actual finite sum, valid at every positive scale. -/
theorem manuscriptCompactPrimeSum_growth {x : ℝ} (hx : 0 < x) :
    ‖manuscriptCompactPrimeSum x‖ ≤ 256 * Real.log 4 * Real.sqrt x +
      1/(4096 * Real.sqrt x) := by
  have he := (le_max_left ..).trans_lt (manuscriptCompact_both_errors_lt hx)
  have hs := Real.sqrt_pos.mpr hx
  have h := norm_le_norm_sub_add ((Real.sqrt x : ℂ) * manuscriptCompactPrimeSum x)
    ((splitDifference manuscriptWindow x : ℝ) : ℂ)
  rw [norm_sub_rev] at h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h
  apply (mul_le_mul_iff_of_pos_left hs).mp
  rw [mul_add, show Real.sqrt x * (256 * Real.log 4 * Real.sqrt x) = 256 * Real.log 4 * x by
    linear_combination (256 * Real.log 4) * Real.mul_self_sqrt hx.le,
    show Real.sqrt x * (1/(4096*Real.sqrt x)) = 1/4096 by field_simp]
  linarith [manuscript_signed_chebyshev hx]

theorem manuscriptCompactPrimeSum_le_355_sqrt {x : ℝ} (hx : 4 ≤ x) :
    ‖manuscriptCompactPrimeSum x‖ ≤ 355 * Real.sqrt x := by
  have he := manuscriptCompactPrimeSum_growth (x := x) (by linarith)
  have hs : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hl : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hsmall : 1/(4096 * Real.sqrt x) ≤ 1/4096 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  rw [hl] at he
  nlinarith [mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Real.sqrt_nonneg x)]

theorem tendsto_compactPrimeSum_div_sqrt :
    Tendsto (fun x : ℝ ↦ manuscriptCompactPrimeSum x / (Real.sqrt x : ℂ)) atTop (𝓝 0) := by
  have hzero := tendsto_manuscriptCompactPrimeSum_sub_normalized.mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_sqrt_atTop.inv_tendsto_atTop)
  have hprime := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_manuscript_split_div
  have hh := hzero.add hprime
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change (_ - (↑(splitDifference manuscriptWindow x / Real.sqrt x) : ℂ)) * (↑((Real.sqrt x)⁻¹) : ℂ) + (↑(splitDifference manuscriptWindow x / x) : ℂ) = _
  push_cast
  have hsq : (Real.sqrt x : ℂ)^2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  have hs : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  have hcx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [← hsq]
  field_simp
  ring

/-- The contribution of all retained nonzero compact frequencies. -/
def manuscriptNonzeroModes (x : ℝ) : ℂ :=
  ∑ n ∈ (manuscriptOrbitBand (manuscriptOrbitDepth x)).erase 0,
    manuscriptOrbitCoeff n * manuscriptOrbitPrimeMode x n

def manuscriptZeroMode (x : ℝ) : ℂ := manuscriptOrbitCoeff 0 * manuscriptOrbitPrimeMode x 0

theorem manuscriptNonzeroModes_add_zero (x : ℝ) :
    manuscriptNonzeroModes x + manuscriptZeroMode x = manuscriptCompactPrimeSum x := by
  apply Finset.sum_erase_add
  exact mem_Icc.mpr ⟨by simpa only [neg_nonpos] using (show (0:ℤ) ≤ 2^((manuscriptOrbitDepth x)+10) by positivity), by positivity⟩

/-- Together, the other retained arithmetic modes cancel the full leading
zeroth mode, in relative error along all real scales tending to infinity. -/
theorem tendsto_nonzeroModes_div_zeroMode :
    Tendsto (fun x : ℝ ↦ manuscriptNonzeroModes x / manuscriptZeroMode x) atTop (𝓝 (-1)) := by
  obtain ⟨c,hc,hZ⟩ := manuscriptOrbit_zero_sqrt_lower
  have hlim := (tendsto_zero_iff_norm_tendsto_zero.mp tendsto_compactPrimeSum_div_sqrt).div_const c
  have hrel : Tendsto (fun x : ℝ ↦ manuscriptCompactPrimeSum x / manuscriptZeroMode x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (.of_forall (fun _ ↦ norm_nonneg _)) _ (by simpa using hlim)
    filter_upwards [hZ,eventually_gt_atTop (0:ℝ)] with x hZ hx
    change c*Real.sqrt x ≤ ‖manuscriptZeroMode x‖ at hZ
    have hp := Real.sqrt_pos.mpr hx
    simp only [norm_div, abs_of_pos hp]
    rw [div_div, mul_comm (Real.sqrt x) c]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc hp) hZ
  have ht := hrel.sub_const 1
  rw [zero_sub] at ht
  apply ht.congr'
  filter_upwards [hZ,eventually_gt_atTop (0:ℝ)] with x hZ hx
  have hn : manuscriptZeroMode x ≠ 0 := norm_pos_iff.mp ((mul_pos hc (Real.sqrt_pos.mpr hx)).trans_le hZ)
  rw [← manuscriptNonzeroModes_add_zero, add_div, div_self hn, add_sub_cancel_right]

theorem riemannHypothesis_of_compactPrimeSum_bound
    (h : ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → ‖manuscriptCompactPrimeSum x‖ ≤ C) :
    RiemannHypothesis :=
  riemannHypothesis_of_manuscript_count_discrepancy (manuscriptCompactPrimeSum_iff_count_discrepancy.mp h)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactPrimeSum_growth
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactPrimeSum_le_355_sqrt
#print axioms CompactDualSpectrum.FloorIteration.tendsto_compactPrimeSum_div_sqrt
#print axioms CompactDualSpectrum.FloorIteration.manuscriptNonzeroModes_add_zero
#print axioms CompactDualSpectrum.FloorIteration.tendsto_nonzeroModes_div_zeroMode
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_compactPrimeSum_bound
