import ManuscriptThetaDiscrepancy
import ManuscriptCompactTailRate

noncomputable section
open Set MeasureTheory CompactDualHeight

namespace CompactDualSpectrum.FloorIteration

/-- Total variation of the fixed signed physical packet over its support. -/
def manuscriptDyadicVariation : ℝ := ∫ u in Icc (1/2:ℝ) 4, |deriv manuscriptDyadicWeight u|

/-- Any estimate for the split Chebyshev discrepancy on the current shell
bounds the actual finite compact sum, including its omitted Fourier tail. -/
theorem manuscript_compact_le_local_theta {x E : ℝ} (hx : 0 < x)
    (hE : ∀ t ∈ Icc (x/2) (4*x), |splitTheta t - t/2| ≤ E) :
    ‖manuscriptCompactPrimeSum x‖ ≤ (2*E*manuscriptDyadicVariation + 1/4096)/Real.sqrt x := by
  have hs := Real.sqrt_pos.mpr hx
  have hcut := (le_max_left ..).trans_lt (manuscriptCompact_both_errors_lt hx)
  have hprime := manuscript_signed_le_local_theta hx hE
  change |splitDifference manuscriptWindow x| ≤ 2*E*manuscriptDyadicVariation at hprime
  have h := norm_le_norm_sub_add ((Real.sqrt x : ℂ)*manuscriptCompactPrimeSum x)
    (splitDifference manuscriptWindow x : ℂ)
  rw [norm_sub_rev] at h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h
  rw [le_div_iff₀ hs, mul_comm]
  linarith

/-- Transfer of a square-root estimate for theta on a finite interval. The
numerical input has the statement of Bennett et al., Theorem 1.9, for q=4. -/
theorem manuscript_compact_finite_range_of_theta
    (hθ : ∀ t : ℝ, 1 ≤ t → t ≤ 4*10^13 → |splitTheta t - t/2| ≤ 2.072 * Real.sqrt t)
    {x : ℝ} (hx : 4 ≤ x) (hx' : x ≤ 10^13) :
    ‖manuscriptCompactPrimeSum x‖ ≤ 8.288*manuscriptDyadicVariation + 1/8192 := by
  have hx0 : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hx0
  have hs2 : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hloc (t : ℝ) (ht : t ∈ Icc (x/2) (4*x)) :
      |splitTheta t - t/2| ≤ 4.144 * Real.sqrt x := by
    have h := hθ t (by linarith [ht.1]) (by linarith [ht.2])
    have ht' := Real.sqrt_le_sqrt ht.2
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at ht'
    linarith
  apply (manuscript_compact_le_local_theta hx0 hloc).trans
  rw [div_le_iff₀ hs]
  nlinarith

/-- Transfer of the published logarithmic theta error from Corollary 1.7
of Bennett et al. The arithmetic inequality is an explicit hypothesis. -/
theorem manuscript_compact_log_saving_of_theta
    (hθ : ∀ t : ℝ, 10^6 ≤ t → |splitTheta t - t/2| ≤ 0.024*t/Real.log t)
    {x : ℝ} (hx : 2*10^6 ≤ x) :
    ‖manuscriptCompactPrimeSum x‖ ≤
      0.192 * manuscriptDyadicVariation * Real.sqrt x / Real.log (x/2) + 1/(4096*Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hx0
  have hl := Real.log_pos (show 1 < x/2 by linarith)
  have hloc (t : ℝ) (ht : t ∈ Icc (x/2) (4*x)) :
      |splitTheta t - t/2| ≤ (0.096*x)/Real.log (x/2) := by
    have h := hθ t (by linarith [ht.1])
    apply h.trans
    have htlog := Real.log_le_log (by positivity) ht.1
    exact div_le_div₀ (by positivity)
      (by linarith [ht.2]) hl htlog
  apply (manuscript_compact_le_local_theta hx0 hloc).trans_eq
  generalize hL : Real.log (x/2) = L at *
  have hsq := Real.sq_sqrt hx0.le
  generalize hroot : Real.sqrt x = r at *
  rw [← hsq]
  field_simp
  ring

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_le_local_theta
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_finite_range_of_theta
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_log_saving_of_theta
