import GaussianWindowContinuation
import GaussianPrimeSquareTransfer
import LandauSmallScales
import ManuscriptSquareScales

noncomputable section
open CompactDualHeight MeasureTheory Filter Set
open scoped Topology Asymptotics

namespace CompactDualSpectrum.FloorIteration

/-- Discrepancy of the manuscript's ordinary split-prime sum from its limiting density. -/
def manuscriptPrimeError (x : ℝ) : ℝ :=
  splitWindow manuscriptWindow x - (∫ y : ℝ in Ioi 0, manuscriptWindow y)*x

/-- The centered Gaussian prime-power sum attains arbitrarily small multiples
of the square root on every tail of the real scales. -/
theorem manuscript_gaussian_recurrent_small {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ x : ℝ, A ≤ x ∧
      |(gaussianWFull x).re - (∫ y : ℝ in Ioi 0, manuscriptWindow y)*x| ≤ ε * Real.sqrt x := by
  let D : ℝ := ∫ y : ℝ in Ioi 0, manuscriptWindow y
  have hlin : (fun x : ℝ ↦ D*x) =O[atTop] (fun x : ℝ ↦ x) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left D
  apply landau_recurrent_sqrt_small (B := gaussianWCenteredCont)
    (gaussianWFull_re_continuousOn_Ici_one.sub (continuousOn_const.mul continuousOn_id))
    (gaussianWFull_re_isBigO.sub hlin) _ (fun z hz ↦ gaussianWCenteredCont_eq_tail_one hz) hε hA
  intro r hr
  exact analyticAt_gaussianWCenteredCont (by linarith [hr.2])

/-- A strictly increasing sequence of genuine arithmetic scales has
normalized ordinary split-prime discrepancy tending to minus one. -/
theorem manuscript_prime_error_subsequence :
    ∃ u : ℕ → ℝ, StrictMono u ∧ Tendsto u atTop atTop ∧ (∀ n, 4 ≤ u n) ∧
      Tendsto (fun n ↦ manuscriptPrimeError (u n) / Real.sqrt (u n)) atTop (𝓝 (-1)) := by
  let D : ℝ := ∫ y : ℝ in Ioi 0, manuscriptWindow y
  have hsmall (n : ℕ) := manuscript_gaussian_recurrent_small
    (show 0 < 1 / ((n:ℝ)+1) by positivity) (show (1:ℝ) ≤ (n:ℝ)+4 by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose u hu herror using hsmall
  have h4 (n : ℕ) : 4 ≤ u n := by linarith [hu n, Nat.cast_nonneg (α := ℝ) n]
  have hu' : Tendsto u atTop atTop := tendsto_atTop_mono
    (fun n ↦ (by linarith [hu n] : (n:ℝ) ≤ u n)) tendsto_natCast_atTop_atTop
  have hG : Tendsto (fun n ↦ ((gaussianWFull (u n)).re-D*u n)/Real.sqrt (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ ↦ abs_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have hpos : 0 < Real.sqrt (u n) := Real.sqrt_pos.mpr (by linarith [h4 n])
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact herror n
  have hP := manuscript_centered_bias_on_scales (D := D) hu' hG
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop hu'
  exact ⟨u ∘ φ, hm, hu'.comp hφ.tendsto_atTop, fun n ↦ h4 (φ n), hP.comp hφ.tendsto_atTop⟩

/-- Every global constant in the proposed inequality is at least one. -/
theorem one_le_manuscript_discrepancy_constant {C : ℝ}
    (hC : ∀ x : ℝ, 4 ≤ x → |manuscriptPrimeError x| ≤ C*Real.sqrt x) : 1 ≤ C := by
  obtain ⟨u,_,_,hu,h⟩ := manuscript_prime_error_subsequence
  have hlim : Tendsto (fun n ↦ |manuscriptPrimeError (u n) / Real.sqrt (u n)|)
      atTop (𝓝 1) := by simpa using h.abs
  apply le_of_tendsto' hlim
  intro n
  have hpos : 0 < Real.sqrt (u n) := Real.sqrt_pos.mpr (by linarith [hu n])
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact hC _ (hu n)

/-- Every constant strictly above one works throughout arbitrarily late intervals
of length a fixed positive multiple of the square root of the starting scale. -/
theorem manuscript_prime_error_on_recurrent_intervals {C : ℝ} (hC : 1 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, ∃ x : ℝ, max 4 A ≤ x ∧
      ∀ y ∈ Icc x (x+c*Real.sqrt x), |manuscriptPrimeError y| ≤ C*Real.sqrt y := by
  let D : ℝ := ∫ y : ℝ in Ioi 0, manuscriptWindow y
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (compact_of_support_interval (manuscriptWindow_support.trans Ioc_subset_Icc_self))
    manuscriptWindow_contDiff (by simp)
  let K : ℝ := 32*Real.log 4*L + |D|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let c : ℝ := min 1 ((C-1) / (2*(K+1)))
  have hc : 0 < c := lt_min zero_lt_one (div_pos (sub_pos.mpr hC) (by positivity))
  have hcle : c ≤ 1 := min_le_left _ _
  refine ⟨c,hc,fun A ↦ ?_⟩
  obtain ⟨u,_,hu,h4,herror⟩ := manuscript_prime_error_subsequence
  have hlarge := hu.eventually (eventually_ge_atTop (max 4 A))
  have hmid := herror.abs.eventually (gt_mem_nhds (show |(-1:ℝ)| < (1+C)/2 by rw [abs_neg,abs_one]; linarith))
  obtain ⟨n, hn, hnerr⟩ := (hlarge.and hmid).exists
  let x := u n
  have hx4 := h4 n
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsmall : |manuscriptPrimeError x| ≤ ((1+C)/2) * Real.sqrt x := by
    change |manuscriptPrimeError x / Real.sqrt x| < (1+C)/2 at hnerr
    rw [abs_div,abs_of_pos hsx, div_lt_iff₀ hsx] at hnerr
    exact hnerr.le
  refine ⟨x, hn, fun y hy ↦ ?_⟩
  have hstep := sub_nonneg.mpr hy.1
  have hroot : Real.sqrt x ≤ x := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hx0.le, ?_⟩
    have hx1 : 1 ≤ x := by change 1 ≤ u n; linarith
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx1)]
  have hnear : y ≤ 4*x := by
    have h := mul_le_mul_of_nonneg_right hcle hsx.le
    linarith [hy.2]
  have hd := splitWindow_local_lipschitz hL manuscriptWindow_support hx0 hy.1 hnear
  have hdiff : |manuscriptPrimeError y - manuscriptPrimeError x| ≤ K * (y-x) := by
    rw [show manuscriptPrimeError y - manuscriptPrimeError x =
      (splitWindow manuscriptWindow y - splitWindow manuscriptWindow x) - D*(y-x) by
        dsimp [manuscriptPrimeError,D]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hstep]
    dsimp only [K]
    linarith [hd]
  have hinc : K*(y-x) ≤ ((C-1)/2)*Real.sqrt x := by
    have hyc : y-x ≤ c * Real.sqrt x := by linarith [hy.2]
    calc
      _ ≤ (K+1)*(c*Real.sqrt x) := mul_le_mul (by linarith) hyc hstep (by positivity)
      _ ≤ (K+1)*(((C-1)/(2*(K+1)))*Real.sqrt x) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  calc
    _ ≤ |manuscriptPrimeError y - manuscriptPrimeError x| + |manuscriptPrimeError x| := by
      simpa using abs_sub_le (manuscriptPrimeError y) (manuscriptPrimeError x) 0
    _ ≤ C*Real.sqrt x := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.1) (by linarith)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_gaussian_recurrent_small
#print axioms CompactDualSpectrum.FloorIteration.manuscript_prime_error_subsequence
#print axioms CompactDualSpectrum.FloorIteration.one_le_manuscript_discrepancy_constant
#print axioms CompactDualSpectrum.FloorIteration.manuscript_prime_error_on_recurrent_intervals
