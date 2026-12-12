import ManuscriptSplitCancellation
import SignedSplitScaleAverage

noncomputable section
open MeasureTheory Filter Set Finset ArithmeticFunction
open scoped Topology ContDiff LSeries.notation

namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight ArithmeticFunction.vonMangoldt

private def unsignedResidueWindow (x : ℝ) : ℝ :=
  ∑' n : ℕ, residueClass (1 : ZMod 4) n * manuscriptWindow (n / x)

private theorem unsignedResidueWindow_eq {x : ℝ} (hx : 0 < x) :
    unsignedResidueWindow x = ∑ n ∈ Finset.Ioc 0 ⌊4 * x⌋₊,
      residueClass (1 : ZMod 4) n * manuscriptWindow (n / x) := by
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · simp [hz]
  · have hw : manuscriptWindow (n / x) = 0 := by
      by_contra hw
      have hb := (div_le_iff₀ hx).mp (manuscriptWindow_support hw).2
      exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz, Nat.le_floor (by linarith)⟩)
    rw [hw, mul_zero]

/-- Removing higher prime powers from the unsigned residue-class sum costs
at most a square-root error, uniformly in the physical scale. -/
private theorem unsignedResidueWindow_sub_split_le {x : ℝ} (hx : 4 ≤ x) :
    |2 * unsignedResidueWindow x - splitWindow manuscriptWindow x| ≤ 1792 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  let S := Finset.Ioc 0 ⌊4 * x⌋₊
  let F := fun n : ℕ ↦ 2 * (residueClass (1 : ZMod 4) n * manuscriptWindow (n / x))
  have hprimes : ∑ n ∈ S with n.Prime, F n = splitWindow manuscriptWindow x := by
    rw [splitWindow_eq_of_cutoff _ manuscriptWindow_support hx0 (show 2*x ≤ 4*x by linarith)]
    unfold PrimeTorus.primeSum
    have hset : PrimeTorus.splitPrimes ⌊4 * x⌋₊ =
        (S.filter Nat.Prime).filter (fun p ↦ p % 4 = 1) := by
      ext p
      simp [PrimeTorus.splitPrimes, S, and_assoc]
    rw [hset]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have hm : (p : ZMod 4) = 1 ↔ p % 4 = 1 := by
      rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast, ZMod.val_one_eq_one_mod]
    simp [F, residueClass, Set.indicator_apply, hm, hprime, vonMangoldt_apply_prime, mul_assoc]
  have hrest : 2 * unsignedResidueWindow x - splitWindow manuscriptWindow x =
      ∑ n ∈ S with ¬n.Prime, F n := by
    rw [unsignedResidueWindow_eq hx0, Finset.mul_sum, ← hprimes]
    change (∑ n ∈ S, F n) - _ = _
    linarith [sum_filter_add_sum_filter_not S Nat.Prime F]
  rw [hrest]
  calc
    _ ≤ ∑ n ∈ S with ¬n.Prime, |F n| := abs_sum_le_sum_abs ..
    _ ≤ ∑ n ∈ S with ¬n.Prime, 64 * vonMangoldt n := by
      apply sum_le_sum
      intro n _
      have hn := residueClass_nonneg (1 : ZMod 4) n
      dsimp only [F]
      rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hn (manuscriptWindow_nonneg _)))]
      nlinarith [mul_le_mul_of_nonneg_left (manuscriptWindow_le_thirtyTwo (n / x)) hn,
        residueClass_le (1 : ZMod 4) n]
    _ = 64 * (Chebyshev.psi (4 * x) - Chebyshev.theta (4 * x)) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
    _ ≤ 64 * (14 * Real.sqrt (4 * x)) := by
      gcongr
      exact psi_sub_theta_le_fourteen_sqrt (by linarith)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
      ring

/-- The unsigned manuscript window has density given by its ordinary integral.
The factor two in `splitWindow` compensates for the residue of the progression
`p ≡ 1 (mod 4)`. The limit is along every positive real scale tending to infinity. -/
theorem tendsto_manuscript_splitWindow_div :
    Tendsto (fun x : ℝ ↦ splitWindow manuscriptWindow x / x) atTop
      (𝓝 (∫ y in Set.Ioi 0, manuscriptWindow y)) := by
  have hs : Function.support manuscriptWindow ⊆ Set.Icc (1 / 2) 2 :=
    manuscriptWindow_support.trans Set.Ioc_subset_Icc_self
  have ht := closure_minimal hs isClosed_Icc
  have hres := WienerIkehara.tendsto_sum_div_smooth_real split_residue_wiener_ikehara
    manuscriptWindow_contDiff (compact_of_support_interval hs)
    (fun t h ↦ lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (ht h).1)
  have hmain : Tendsto (fun x : ℝ ↦ 2 * (unsignedResidueWindow x / x)) atTop
      (𝓝 (∫ y in Set.Ioi 0, manuscriptWindow y)) := by
    simpa only [unsignedResidueWindow, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_mul] using hres.const_mul 2
  have herr : Tendsto (fun x : ℝ ↦ (2 * unsignedResidueWindow x - splitWindow manuscriptWindow x) / x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).const_mul (1792:ℝ)
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) _ (by simpa using hlim)
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [abs_div, abs_of_pos hx0]
    apply (div_le_iff₀ hx0).mpr
    calc
      _ ≤ 1792 * Real.sqrt x := unsignedResidueWindow_sub_split_le hx
      _ = 1792 * (Real.sqrt x)⁻¹ * x := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hx0)]
        nlinarith [Real.sq_sqrt hx0.le]
  convert hmain.sub herr using 1
  · ext x
    ring
  · simp

/-- The unsigned density constant is the square of the response at the
right-hand endpoint of the packet's Mellin strip. -/
theorem manuscript_split_density_eq_response :
    (((∫ y : ℝ in Set.Ioi 0, manuscriptWindow y) : ℝ) : ℂ) = boxResponse (1 / 2) ^ 2 := by
  have h := manuscriptWindow_mellin 1 (by norm_num)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  simpa [mellin, integral_complex_ofReal] using h

theorem manuscript_split_density_pos : 0 < ∫ y : ℝ in Set.Ioi 0, manuscriptWindow y := by
  refine lt_of_le_of_ne (integral_nonneg manuscriptWindow_nonneg) ?_
  intro hz
  have he := manuscript_split_density_eq_response
  rw [← hz, Complex.ofReal_zero] at he
  exact (pow_ne_zero 2 (boxResponse_ne_zero (1 / 2) (by norm_num))) he.symm

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscript_splitWindow_div
#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_density_eq_response

#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_density_pos
