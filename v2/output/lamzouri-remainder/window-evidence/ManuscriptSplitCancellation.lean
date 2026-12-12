import WISmooth
import ManuscriptFrequencyOne
import ManuscriptPacketSmoothness
import Mathlib.NumberTheory.LSeries.PrimesInAP

noncomputable section
open MeasureTheory Filter Set Finset ArithmeticFunction
open scoped Topology ContDiff LSeries.notation Asymptotics

namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight ArithmeticFunction.vonMangoldt

private abbrev lambdaOne := residueClass (1 : ZMod 4)

/-- The progression one modulo four has residue one half in the Tauberian theorem. -/
theorem split_residue_wiener_ikehara :
    IsWienerIkehara (residueClass (1 : ZMod 4)) (Real.log 4 + 4) (1 / 2) (LFunctionResidueClassAux (1 : ZMod 4)) := by
  refine ⟨residueClass_nonneg _, ?_, continuousOn_LFunctionResidueClassAux _, ?_⟩
  · intro n
    calc
      _ ≤ ∑ i ∈ range n, vonMangoldt i := sum_le_sum fun i _ ↦ residueClass_le _ _
      _ ≤ Chebyshev.psi (n:ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_range.mp hi).le⟩
        · exact fun _ _ _ ↦ vonMangoldt_nonneg
      _ ≤ _ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  · have h := eqOn_LFunctionResidueClassAux (a := (1 : ZMod 4)) isUnit_one
    intro s hs
    convert h hs using 1
    norm_num [show Nat.totient 4 = 2 by decide]

private theorem dyadicWeight_supp : Function.support manuscriptDyadicWeight ⊆ Set.Icc (1 / 2) 4 := by
  intro t ht
  by_contra h
  have h₁ : manuscriptWindow t = 0 := by
    by_contra hw
    obtain ⟨a,b⟩ := manuscriptWindow_support hw
    exact h ⟨a.le, by linarith⟩
  have h₂ : manuscriptWindow (t / 2) = 0 := by
    by_contra hw
    obtain ⟨a,b⟩ := manuscriptWindow_support hw
    exact h ⟨by linarith, by linarith⟩
  exact ht (by simp [manuscriptDyadicWeight,h₁,h₂])

private theorem dyadicWeight_abs_le (t : ℝ) : |manuscriptDyadicWeight t| ≤ 64 := by
  unfold manuscriptDyadicWeight
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith [manuscriptWindow_le_thirtyTwo t,
    manuscriptWindow_le_thirtyTwo (t / 2), manuscriptWindow_nonneg t, manuscriptWindow_nonneg (t / 2)]

/-- Von Mangoldt weights in the progression one modulo four, including prime powers,
against the manuscript's signed frequency-one packet at scale `x`. -/
def manuscriptResidueWindow (x : ℝ) : ℝ :=
  ∑' n : ℕ, residueClass (1 : ZMod 4) n * manuscriptDyadicWeight (n / x)

private theorem manuscript_residue_window_eq {x : ℝ} (hx : 0 < x) :
    manuscriptResidueWindow x = ∑ n ∈ Finset.Ioc 0 ⌊4 * x⌋₊, lambdaOne n * manuscriptDyadicWeight (n / x) := by
  unfold manuscriptResidueWindow
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · simp [hz]
  · have hw : manuscriptDyadicWeight (n / x) = 0 := by
      by_contra hw
      have hb := (div_le_iff₀ hx).mp (dyadicWeight_supp hw).2
      exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz, Nat.le_floor hb⟩)
    rw [hw,mul_zero]

/-- Removing higher prime powers from the residue-class sum costs at most a
square-root term at the full physical cutoff. -/
theorem manuscript_residue_window_sub_split_le {x : ℝ} (hx : 4 ≤ x) :
    |2 * manuscriptResidueWindow x - splitDifference manuscriptWindow x| ≤ 3584 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  let S := Finset.Ioc 0 ⌊4 * x⌋₊
  let F := fun n : ℕ ↦ 2 * (lambdaOne n * manuscriptDyadicWeight (n / x))
  have he : ∑ n ∈ S with n.Prime, F n = splitDifference manuscriptWindow x := by
    rw [manuscript_split_sum]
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
    simp [F,lambdaOne,residueClass,Set.indicator_apply,hm,hprime,vonMangoldt_apply_prime,
      mul_assoc]
  have hall := sum_filter_add_sum_filter_not S Nat.Prime F
  have hrest : 2 * manuscriptResidueWindow x - splitDifference manuscriptWindow x =
      ∑ n ∈ S with ¬n.Prime, F n := by
    rw [manuscript_residue_window_eq hx0, Finset.mul_sum, ←he]
    change (∑ n ∈ S, F n) - _ = _
    linarith
  rw [hrest]
  calc
    _ ≤ ∑ n ∈ S with ¬n.Prime, |F n| := abs_sum_le_sum_abs ..
    _ ≤ ∑ n ∈ S with ¬n.Prime, 128 * vonMangoldt n := by
      apply sum_le_sum
      intro n _
      have hn := residueClass_nonneg (1 : ZMod 4) n
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_nonneg hn]
      nlinarith [mul_le_mul_of_nonneg_left (dyadicWeight_abs_le (n / x)) hn, residueClass_le (1 : ZMod 4) n]
    _ = 128 * (Chebyshev.psi (4 * x) - Chebyshev.theta (4 * x)) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
    _ ≤ 128 * (14 * Real.sqrt (4 * x)) := by
      gcongr
      exact psi_sub_theta_le_fourteen_sqrt (by linarith)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
      ring

/-- Controlling the progression-weighted sum at square-root scale is equivalent to
controlling the signed sum over ordinary split primes at that scale. -/
theorem manuscript_residue_sqrt_iff_split_sqrt :
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |manuscriptResidueWindow x| ≤ C * Real.sqrt x) ↔
      (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |splitDifference manuscriptWindow x| ≤ C * Real.sqrt x) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨2 * C + 3584, fun x hx ↦ ?_⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (manuscript_residue_window_sub_split_le hx)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hC x hx)
    apply abs_le.mpr
    constructor <;> nlinarith
  · rintro ⟨C, hC⟩
    refine ⟨(C + 3584) / 2, fun x hx ↦ ?_⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (manuscript_residue_window_sub_split_le hx)
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hC x hx)
    apply abs_le.mpr
    constructor <;> nlinarith

/-- The linear term in the signed frequency-one sum for the manuscript's packet
vanishes as the real scale tends to infinity. -/
theorem tendsto_manuscript_split_div :
    Tendsto (fun x : ℝ ↦ splitDifference manuscriptWindow x / x) atTop (𝓝 0) := by
  have hΨ : ContDiff ℝ ∞ manuscriptDyadicWeight := by
    unfold manuscriptDyadicWeight
    have := manuscriptWindow_contDiff
    fun_prop
  have hts := closure_minimal dyadicWeight_supp isClosed_Icc
  have hp := WienerIkehara.tendsto_sum_div_smooth_real split_residue_wiener_ikehara hΨ
    (compact_of_support_interval dyadicWeight_supp) (fun t ht ↦ lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (hts ht).1)
  have hr : Tendsto (fun x : ℝ ↦ 2 * (manuscriptResidueWindow x / x)) atTop (𝓝 0) := by
    rw [manuscript_dyadic_mass_zero, mul_zero] at hp
    simpa [manuscriptResidueWindow] using hp.const_mul 2
  have hdiff : Tendsto (fun x : ℝ ↦ (2 * manuscriptResidueWindow x - splitDifference manuscriptWindow x)/x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).const_mul (3584:ℝ)
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ abs_nonneg _)) _ (by simpa using hlim)
    filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [abs_div, abs_of_pos hx0]
    apply (div_le_iff₀ hx0).mpr
    calc
      _ ≤ 3584 * Real.sqrt x := manuscript_residue_window_sub_split_le hx
      _ = 3584 * (Real.sqrt x)⁻¹ * x := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hx0)]
        nlinarith [Real.sq_sqrt hx0.le]
  convert hr.sub hdiff using 1
  · ext x
    ring
  · simp

/-- Unconditional sublinear cancellation of the ordinary split-prime sum
with the signed weight `2 * W(t) - W(t / 2)`. -/
theorem manuscript_split_isLittleO :
    (fun x ↦ splitDifference manuscriptWindow x) =o[atTop] (fun x : ℝ ↦ x) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr tendsto_manuscript_split_div
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx h
  exact (hx.ne' h).elim

/-- The frequency-one estimate holds simultaneously for every cutoff containing the
support of the packet, for all sufficiently large real scales. -/
theorem manuscript_completed_frequency_one_sublinear {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℕ, 2 * x < N →
      ‖completedModeWindow N (fun n ↦ manuscriptWindow ((n : ℝ) / (2*x))) 1‖ ≤ ε * x := by
  have hhalf : 0 < ε / 2 := by positivity
  have hsplit := manuscript_split_isLittleO.def hhalf
  have hs := manuscriptWindow_support.trans Ioc_subset_Icc_self
  have hsmall := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul (3584:ℝ)).eventually
    (gt_mem_nhds (show 3584 * 0 < ε / 2 by linarith))
  filter_upwards [hsplit, hsmall, eventually_ge_atTop (4:ℝ)] with x hS hsmall hx N hN
  have hx0 : 0 < x := by linarith
  have hx2 : 2 < x := by linarith
  have hl : 3584 * (Real.sqrt x)⁻¹ ≤ ε / 2 := le_of_lt hsmall
  have hpower : 3584 * Real.sqrt x ≤ ε / 2 * x := by
    calc
      _ = (3584 * (Real.sqrt x)⁻¹) * x := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hx0)]
        nlinarith [Real.sq_sqrt hx0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hx0.le
  have hmode := completedModeWindow_eq_physical_cutoff hs hx2 N (Nat.factorial (2*N)) hN
    (fun n hn hn' ↦ Nat.dvd_factorial hn hn'.le) (a := 1) (by simp)
  rw [hmode, completedEulerCutoff, ← gaussian_difference_eq_finite_euler_window hs hx2 N hN]
  have he := gaussian_sub_split_norm_le_sqrt manuscriptWindow (B := 32) (by norm_num)
    (fun u ↦ ⟨manuscriptWindow_nonneg u, manuscriptWindow_le_thirtyTwo u⟩) manuscriptWindow_support hx
  have htra := norm_le_norm_sub_add (gaussianDifference (fun t ↦ (manuscriptWindow t : ℂ)) x)
    (splitDifference manuscriptWindow x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at htra
  simp only [Real.norm_eq_abs, abs_of_pos hx0] at hS
  linarith

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_residue_window_sub_split_le
#print axioms CompactDualSpectrum.FloorIteration.manuscript_residue_sqrt_iff_split_sqrt
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscript_split_div
#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_isLittleO

#print axioms CompactDualSpectrum.FloorIteration.manuscript_completed_frequency_one_sublinear
