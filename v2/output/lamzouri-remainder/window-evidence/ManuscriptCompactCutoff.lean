import ManuscriptCompactOrbit
import ManuscriptDyadicRate
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight

/-- The symmetric finite set of compact harmonics retained at depth `k`. -/
def manuscriptOrbitBand (k : ℕ) : Finset ℤ :=
  Finset.Icc (-((2:ℤ)^(k+10))) ((2:ℤ)^(k+10))

/-- A fixed constant controlling the normalized compact-frequency tail. -/
def manuscriptOrbitTailConstant : ℝ :=
  (2+Real.sqrt 2)*(16*Real.log 4)*(∑' n : ℤ, 1 / (n:ℝ)^2)

theorem manuscriptOrbitTailConstant_value :
    manuscriptOrbitTailConstant = (2+Real.sqrt 2)*(16*Real.log 4)*(Real.pi^2/3) := by
  have hs : Summable (fun n : ℤ ↦ 1/(n:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  have h := tsum_nat_add_neg hs
  simp only [Int.cast_natCast, Int.cast_neg, even_two.neg_pow, Int.cast_zero, zero_pow two_ne_zero,
    div_zero, add_zero, ← two_mul, tsum_mul_left, hasSum_zeta_two.tsum_eq] at h
  unfold manuscriptOrbitTailConstant
  rw [← h]
  ring

/-- A numerical upper bound for the scale-independent truncation error. -/
theorem manuscriptOrbitTailConstant_lt : manuscriptOrbitTailConstant < 250 := by
  have h₂ : Real.sqrt 2 < 1.415 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hlog : Real.log 4 < 1.388 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  rw [manuscriptOrbitTailConstant_value]
  have hcalc : (2+Real.sqrt 2)*(16*Real.log 4)*(Real.pi^2/3) ≤
      (2+(1.415:ℝ))*(16*1.388)*(3.1416^2/3) := by
    gcongr
    exact Real.pi_lt_d4.le
  exact hcalc.trans_lt (by norm_num)

/-- A harmonic outside the band pays both for the growing scale and for
the dyadic box prefactor, leaving the summable inverse-square majorant. -/
theorem manuscriptOrbitCoeff_bound_outside_band {x : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hx : Real.sqrt x ≤ (2:ℝ)^(k^2)) {n : ℤ} (hn : n ∉ manuscriptOrbitBand k) :
    Real.sqrt x * ‖manuscriptOrbitCoeff n‖ ≤ 1 / (n:ℝ)^2 := by
  have hband : (2:ℝ)^(k+10) < |(n:ℝ)| := by
    have hi : (2:ℤ)^(k+10) < |n| := by
      by_contra! h
      exact hn (Finset.mem_Icc.mpr (abs_le.mp h))
    exact_mod_cast hi
  let b := |(n:ℝ)|
  have hb₁ : 1 ≤ b := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hband.le
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  let t := -2*Real.pi*(n:ℝ)/4
  have htmag : |t| = (Real.pi/2)*b := by
    simp [t, b, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    ring
  have htpos : 0 < |t| := by rw [htmag]; positivity
  have hfrac : (3/4)/|t| ≤ 1/b := by
    rw [div_le_div_iff₀ htpos hb, htmag]
    nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi hb.le]
  have hc : ‖manuscriptOrbitCoeff n‖ ≤ (2:ℝ)^(2*k*(k+1)+16*k) * (1/b)^(4*k) := by
    have h := boxResponse_imag_decay k (abs_pos.mp htpos)
    have hnorm : ‖manuscriptOrbitCoeff n‖ =
        (1/4 : ℝ) * ‖boxResponse ((t:ℂ)*Complex.I)‖^2 := by
      rw [manuscriptOrbitCoeff, norm_mul, norm_pow]
      norm_num [t]
    rw [hnorm]
    refine (show (1/4:ℝ)*‖boxResponse ((t:ℂ)*Complex.I)‖^2 ≤ ‖boxResponse ((t:ℂ)*Complex.I)‖^2
      by linarith [sq_nonneg ‖boxResponse ((t:ℂ)*Complex.I)‖]).trans ?_
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hfrac _) (by positivity))
  have hbig : (2:ℝ)^(k^2) * (2:ℝ)^(2*k*(k+1)+16*k) ≤ b^(3*k) := by
    calc
      _ = (2:ℝ)^(k^2+(2*k*(k+1)+16*k)) := (pow_add ..).symm
      _ ≤ (2:ℝ)^((k+10)*(3*k)) := by
        apply pow_le_pow_right₀ (by norm_num)
        nlinarith only [Nat.zero_le k]
      _ = ((2:ℝ)^(k+10))^(3*k) := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hband.le _
  have hdiv : b^(3*k) / b^(4*k) ≤ 1/b^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hb₁ (by omega)
  calc
    _ ≤ (2:ℝ)^(k^2) * ((2:ℝ)^(2*k*(k+1)+16*k) * (1/b)^(4*k)) :=
      mul_le_mul hx hc (norm_nonneg _) (by positivity)
    _ = ((2:ℝ)^(k^2)*(2:ℝ)^(2*k*(k+1)+16*k)) / b^(4*k) := by rw [one_div_pow]; ring
    _ ≤ b^(3*k) / b^(4*k) := div_le_div_of_nonneg_right hbig (by positivity)
    _ ≤ 1/b^2 := hdiv
    _ = _ := by simp [b]

/-- The omitted compact frequencies are dominated by the tail of the ordinary inverse-square series. -/
theorem manuscriptOrbit_cutoff_tail {x : ℝ} (hx : 0 < x) (k : ℕ) (hk : 2 ≤ k)
    (hcut : Real.sqrt x ≤ (2:ℝ)^(k^2)) :
    ‖((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ) -
      ∑ n ∈ manuscriptOrbitBand k, manuscriptOrbitCoeff n * manuscriptOrbitPrimeMode x n‖ ≤
      (2+Real.sqrt 2)*(16*Real.log 4) *
        ∑' n : {j : ℤ // j ∉ manuscriptOrbitBand k}, 1/(n.val:ℝ)^2 := by
  let F := manuscriptOrbitBand k
  let K := (2+Real.sqrt 2)*(16*Real.log 4)
  have hsum : Summable (fun n : ℤ ↦ 1/(n:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have htail : Real.sqrt x * (∑' n : {j : ℤ // j ∉ F}, ‖manuscriptOrbitCoeff n.val‖) ≤
      ∑' n : {j : ℤ // j ∉ F}, 1/(n.val:ℝ)^2 := by
    rw [← tsum_mul_left]
    exact ((summable_manuscriptOrbitCoeff.subtype (↑F : Set ℤ)ᶜ).mul_left _).tsum_le_tsum
      (fun n ↦ manuscriptOrbitCoeff_bound_outside_band hk hcut n.property) (hsum.subtype _)
  calc
    _ ≤ _ := manuscriptOrbit_truncation_bound hx F
    _ = K*(Real.sqrt x * ∑' n : {j : ℤ // j ∉ F}, ‖manuscriptOrbitCoeff n.val‖) := by unfold K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (by dsimp [K]; positivity)

/-- A scale-independent additive constant bounds the complete discarded tail. -/
theorem manuscriptOrbit_explicit_cutoff {x : ℝ} (hx : 0 < x) (k : ℕ) (hk : 2 ≤ k)
    (hcut : Real.sqrt x ≤ (2:ℝ)^(k^2)) :
    ‖((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ) -
      ∑ n ∈ manuscriptOrbitBand k, manuscriptOrbitCoeff n * manuscriptOrbitPrimeMode x n‖ ≤
      manuscriptOrbitTailConstant := by
  have hsum : Summable (fun n : ℤ ↦ 1/(n:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  apply (manuscriptOrbit_cutoff_tail hx k hk hcut).trans
  exact mul_le_mul_of_nonneg_left
    (Summable.tsum_subtype_le _ _ (fun _ ↦ by positivity) hsum) (by positivity)

/-- A canonical depth of size `sqrt(log₂(sqrt x))`, rounded upwards. -/
def manuscriptOrbitDepth (x : ℝ) : ℕ :=
  max 2 ⌈Real.sqrt (Real.log (Real.sqrt x) / Real.log 2)⌉₊

theorem manuscriptOrbitDepth_covers {x : ℝ} (hx : 0 < x) :
    Real.sqrt x ≤ (2:ℝ)^((manuscriptOrbitDepth x)^2) := by
  let q := Real.log (Real.sqrt x) / Real.log 2
  have hr : Real.sqrt q ≤ (manuscriptOrbitDepth x:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have h : q ≤ (manuscriptOrbitDepth x : ℝ)^2 :=
    (show q ≤ Real.sqrt q ^ 2 by rw [Real.sq_sqrt']; exact le_max_left ..).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2)
  apply (Real.log_le_log_iff (Real.sqrt_pos.mpr hx) (by positivity)).mp
  rw [Real.log_pow, Nat.cast_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h

/-- The canonical band radius is at most `2^(12 + sqrt(log₂(sqrt x)))`. -/
theorem manuscriptOrbitBandRadius_le (x : ℝ) :
    (2:ℝ)^(manuscriptOrbitDepth x + 10) ≤
      (2:ℝ)^(12 + Real.sqrt (Real.log (Real.sqrt x) / Real.log 2)) := by
  let t := Real.sqrt (Real.log (Real.sqrt x) / Real.log 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hk : (manuscriptOrbitDepth x : ℝ) ≤ t+2 := by
    change ((max 2 ⌈t⌉₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one ht])
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- The actual finite compact-frequency approximation at physical scale `x`. -/
def manuscriptCompactPrimeSum (x : ℝ) : ℂ :=
  ∑ n ∈ manuscriptOrbitBand (manuscriptOrbitDepth x),
    manuscriptOrbitCoeff n * manuscriptOrbitPrimeMode x n

theorem manuscriptCompactPrimeSum_error {x : ℝ} (hx : 0 < x) :
    ‖((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ) -
      manuscriptCompactPrimeSum x‖ ≤ manuscriptOrbitTailConstant :=
  manuscriptOrbit_explicit_cutoff hx _ (le_max_left ..) (manuscriptOrbitDepth_covers hx)

theorem tendsto_manuscriptOrbitDepth : Tendsto manuscriptOrbitDepth atTop atTop := by
  refine tendsto_atTop.2 fun N ↦ ?_
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_gt_atTop ((2:ℝ)^(N^2)),
    eventually_gt_atTop (0:ℝ)] with x hx hx0
  by_contra! hk
  have hm : (2:ℝ)^((manuscriptOrbitDepth x)^2) ≤ (2:ℝ)^(N^2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hk.le _)
  exact hx.not_ge ((manuscriptOrbitDepth_covers hx0).trans hm)

theorem tendsto_manuscriptOrbitBand :
    Tendsto (fun x : ℝ ↦ manuscriptOrbitBand (manuscriptOrbitDepth x)) atTop atTop := by
  refine tendsto_atTop.2 fun F ↦ ?_
  apply (Filter.eventually_all_finset F).mpr
  intro n _
  filter_upwards [tendsto_manuscriptOrbitDepth.eventually_ge_atTop n.natAbs] with x hx
  have hb : n.natAbs ≤ (2:ℕ)^(manuscriptOrbitDepth x + 10) :=
    hx.trans ((Nat.lt_two_pow_self (n := manuscriptOrbitDepth x)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  change n ∈ Finset.Icc _ _
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  rw [← Int.natCast_natAbs]
  exact_mod_cast hb

/-- The finite compact sum approximates the signed arithmetic value with an
error tending to zero even after normalizing by the square root of the scale. -/
theorem tendsto_manuscriptCompactPrimeSum_sub_normalized :
    Tendsto (fun x : ℝ ↦ manuscriptCompactPrimeSum x -
      ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let K := (2+Real.sqrt 2)*(16*Real.log 4)
  have hlim := ((tendsto_tsum_compl_atTop_zero (fun n : ℤ ↦ 1/(n:ℝ)^2)).comp tendsto_manuscriptOrbitBand).const_mul K
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ (by simpa using hlim)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [norm_sub_rev]
  simpa only [K, manuscriptCompactPrimeSum, one_div] using
    manuscriptOrbit_cutoff_tail hx (manuscriptOrbitDepth x) (le_max_left ..) (manuscriptOrbitDepth_covers hx)

/-- Boundedness of just the retained compact-frequency polynomial at each
real scale is equivalent to the centered ordinary split-prime estimate. -/
theorem manuscriptCompactPrimeSum_iff_count_discrepancy :
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → ‖manuscriptCompactPrimeSum x‖ ≤ C) ↔
    ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      |splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x| ≤ C*Real.sqrt x := by
  rw [← manuscript_signed_sqrt_iff_count_discrepancy]
  have hnorm (x : ℝ) :
      ‖((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ)‖ =
        |splitDifference manuscriptWindow x| / Real.sqrt x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+manuscriptOrbitTailConstant, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have h := norm_sub_norm_le (((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ))
      (manuscriptCompactPrimeSum x)
    rw [hnorm x] at h
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp
      (by linarith [manuscriptCompactPrimeSum_error hx0, hC x hx])
  · rintro ⟨C,hC⟩
    refine ⟨C+manuscriptOrbitTailConstant, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have h := norm_sub_norm_le (manuscriptCompactPrimeSum x)
      (((splitDifference manuscriptWindow x / Real.sqrt x : ℝ):ℂ))
    rw [norm_sub_rev, hnorm x] at h
    linarith [manuscriptCompactPrimeSum_error hx0, (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mpr (hC x hx)]

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbit_explicit_cutoff
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactPrimeSum_error
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactPrimeSum_iff_count_discrepancy

#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbitBandRadius_le

#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbitTailConstant_value

#print axioms CompactDualSpectrum.FloorIteration.manuscriptOrbitTailConstant_lt

#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactPrimeSum_sub_normalized
