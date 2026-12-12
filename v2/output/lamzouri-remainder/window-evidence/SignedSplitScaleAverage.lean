import FloorSplitPrimes

noncomputable section
open Finset
namespace CompactDualSpectrum.FloorIteration

/-- The numerator of the normalized one-scale split-prime count, cut off at the
upper endpoint of the window. -/
def splitWindow (W : ℝ → ℝ) (x : ℝ) : ℝ := PrimeTorus.primeSum ⌊2*x⌋₊ W x

/-- A larger completed cutoff gives the same one-scale split-prime count. -/
theorem splitWindow_eq_of_cutoff (W : ℝ → ℝ) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {y T : ℝ} (hy : 0 < y) (hT : 2*y ≤ T) :
    splitWindow W y = PrimeTorus.primeSum ⌊T⌋₊ W y := by
  unfold splitWindow PrimeTorus.primeSum
  apply sum_subset
  · intro p hp
    obtain ⟨hm, hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans (Nat.floor_mono hT)⟩, hs⟩
  · intro p hp hnot
    obtain ⟨hm, hs'⟩ := mem_filter.mp hp
    have hw : W (p/y) = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,
        Nat.le_floor ((div_le_iff₀ hy).mp (hs hn).2)⟩, hs'⟩)
    rw [hw, mul_zero]

theorem splitDifference_eq (W : ℝ → ℝ) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {x : ℝ} (hx : 0 < x) :
    splitDifference W x = 2 * splitWindow W x - splitWindow W (2*x) := by
  rw [splitWindow_eq_of_cutoff W hs hx (show 2*x ≤ 4*x by linarith),
    splitWindow_eq_of_cutoff W hs (show 0 < 2*x by linarith) (show 2*(2*x) ≤ 4*x by linarith)]
  rfl

/-- The normalized signed sum on a dyadic ladder is exactly its two endpoint
counts. The cutoffs in each occurrence of splitDifference are the physical
cutoffs floor(4y) for that occurrence's own scale y. -/
theorem split_dyadic_telescope (W : ℝ → ℝ) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∑ k ∈ range m, splitDifference W (2^k*x)/(2^k*x) =
      2*(splitWindow W x/x - splitWindow W (2^m*x)/(2^m*x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, splitDifference_eq W hs (by positivity)]
    rw [show (2:ℝ)^(m+1)*x = 2*(2^m*x) by rw [pow_succ]; ring]
    ring

theorem splitWindow_normalized_bounds (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B) {x : ℝ} (hx : 0 < x) :
    0 ≤ splitWindow W x / x ∧ splitWindow W x / x ≤ 4*Real.log 4*B := by
  let s := PrimeTorus.splitPrimes ⌊2*x⌋₊
  have hθ : ∑ p ∈ s, Real.log p ≤ Chebyshev.theta (2*x) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    · exact fun p _ _ ↦ Real.log_natCast_nonneg p
  constructor
  · unfold splitWindow PrimeTorus.primeSum
    exact div_nonneg (sum_nonneg fun p _ ↦ mul_nonneg
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p)) (hW _).1) hx.le
  apply (div_le_iff₀ hx).mpr
  calc
    splitWindow W x ≤ ∑ p ∈ s, (2*B)*Real.log p := by
      unfold splitWindow PrimeTorus.primeSum
      apply sum_le_sum
      intro p _
      calc
        _ ≤ 2*Real.log p*B := mul_le_mul_of_nonneg_left (hW _).2
          (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
        _ = _ := by ring
    _ = (2*B)*∑ p ∈ s, Real.log p := (mul_sum ..).symm
    _ ≤ (2*B)*(Real.log 4*(2*x)) := mul_le_mul_of_nonneg_left
      (hθ.trans (Chebyshev.theta_le_log4_mul_x (by positivity))) (by positivity)
    _ = _ := by ring

/-- Every signed dyadic block of positive length or zero length obeys one
constant independent of both its initial scale and its length. -/
theorem split_dyadic_sum_bound (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {x : ℝ} (hx : 0 < x) (m : ℕ) :
    |∑ k ∈ range m, splitDifference W (2^k*x)/(2^k*x)| ≤ 8*Real.log 4*B := by
  rw [split_dyadic_telescope W hs hx, abs_le]
  obtain ⟨h0,h1⟩ := splitWindow_normalized_bounds W hB hW hx
  obtain ⟨h2,h3⟩ := splitWindow_normalized_bounds W hB hW (show 0 < 2^m*x by positivity)
  constructor <;> linarith

/-- The signed normalized Cesàro average decays uniformly as the number
of doublings increases. -/
theorem split_dyadic_average_bound (W : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B) (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {x : ℝ} (hx : 0 < x) (m : ℕ) :
    |(∑ k ∈ range m, splitDifference W (2^k*x)/(2^k*x)) / m| ≤ 8*Real.log 4*B/m := by
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ m from Nat.cast_nonneg m)]
  exact div_le_div_of_nonneg_right (split_dyadic_sum_bound W hB hW hs hx m) (Nat.cast_nonneg m)

private theorem continuousOn_normalized_split (W : ℝ → ℝ) (hc : Continuous W)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y ↦ splitDifference W y / y) (Set.Icc a b) := by
  let N := ⌊4*b⌋₊
  have hn (y : ℝ) (hy : y ∈ Set.Icc a b) : y ≠ 0 := (ha.trans_le hy.1).ne'
  have hc' : ContinuousOn
      (fun y ↦ (2*PrimeTorus.primeSum N W y - PrimeTorus.primeSum N W (2*y))/y)
      (Set.Icc a b) := by
    unfold PrimeTorus.primeSum
    fun_prop (disch := first | apply hn _ (by assumption) | positivity | grind)
  apply hc'.congr
  intro y hy
  have hy0 := ha.trans_le hy.1
  change splitDifference W y / y = (2*PrimeTorus.primeSum N W y - PrimeTorus.primeSum N W (2*y))/y
  rw [splitDifference_eq W hs hy0, splitWindow_eq_of_cutoff W hs hy0 (show 2*y ≤ 4*b by linarith [hy.2]),
    splitWindow_eq_of_cutoff W hs (show 0 < 2*y by linarith) (show 2*(2*y) ≤ 4*b by linarith [hy.2])]

/-- Some actual scale between the dyadic endpoints attains the signed dyadic
average. Continuity is required only for this interpolation. -/
theorem split_physical_scale_le_dyadic_average (W : ℝ → ℝ) (hc : Continuous W)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2) {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ∃ y ∈ Set.Icc x (2^m*x), |splitDifference W y / y| ≤ 8*Real.log 4*B/m := by
  let f := fun y : ℝ ↦ splitDifference W y / y
  let A := (∑ k ∈ range m, f (2^k*x))/m
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have heq : (∑ _ ∈ range m, A) = ∑ k ∈ range m, f (2^k*x) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hm'
  have hne := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm)
  obtain ⟨i, hi, hlo⟩ := Finset.exists_le_of_sum_le hne heq.ge
  obtain ⟨j, hj, hhi⟩ := Finset.exists_le_of_sum_le hne heq.le
  have hmem (k) (hk : k ∈ range m) : (2:ℝ)^k*x ∈ Set.Icc x (2^m*x) := by
    constructor
    · exact le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num))
    · apply mul_le_mul_of_nonneg_right _ hx.le
      exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hk).le
  obtain ⟨y, hy, he⟩ := isPreconnected_Icc.intermediate_value (hmem _ hi) (hmem _ hj)
    (continuousOn_normalized_split W hc hs hx) (show A ∈ Set.Icc (f (2^i*x)) (f (2^j*x)) from ⟨hlo,hhi⟩)
  refine ⟨y, hy, ?_⟩
  change |f y| ≤ _
  change f y = A at he
  rw [he]
  exact split_dyadic_average_bound W hB hW hs hx m

/-- The relative signed split-prime error approaches zero along arbitrarily
late physical scales. -/
theorem arbitrarily_late_small_split_ratio (W : ℝ → ℝ) (hc : Continuous W)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2) (X : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ y : ℝ, X < y ∧ 0 < y ∧ |splitDifference W y / y| < ε := by
  have hconst : 0 ≤ 8*Real.log 4*B := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (8*Real.log 4*B/ε)
  have hm' : (0:ℝ) < m := lt_of_le_of_lt (div_nonneg hconst he.le) hm
  let x := max 1 (X+1)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)
  obtain ⟨y, hy, hsmall⟩ := split_physical_scale_le_dyadic_average W hc hB hW hs hx
    (show 0 < m by exact_mod_cast hm')
  refine ⟨y, by linarith [hy.1, (le_max_right 1 (X+1))], hx.trans_le hy.1,
    hsmall.trans_lt ((div_lt_iff₀ hm').mpr ?_)⟩
  linarith [(div_lt_iff₀ he).mp hm]

open Filter in
/-- The lower limit of the magnitude of the signed error relative to its scale
is zero along the full positive real axis. -/
theorem liminf_split_ratio_eq_zero (W : ℝ → ℝ) (hc : Continuous W)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2) :
    liminf (fun y : ℝ ↦ |splitDifference W y / y|) atTop = 0 := by
  let f := fun y : ℝ ↦ |splitDifference W y / y|
  have hbot : atTop.IsBoundedUnder (· ≥ ·) f := by
    refine ⟨0, ?_⟩
    change ∀ᶠ y : ℝ in atTop, 0 ≤ f y
    exact Eventually.of_forall fun _ ↦ abs_nonneg _
  have htop : atTop.IsBoundedUnder (· ≤ ·) f := by
    refine ⟨8*Real.log 4*B, ?_⟩
    change ∀ᶠ y : ℝ in atTop, |splitDifference W y/y| ≤ _
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simpa using split_dyadic_sum_bound W hB hW hs hy 1
  change liminf f atTop = 0
  apply le_antisymm _ (le_liminf_of_le htop.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ abs_nonneg _))
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  apply liminf_le_of_frequently_le _ hbot
  apply frequently_atTop.mpr
  intro X
  obtain ⟨y, hy, _, hsmall⟩ := arbitrarily_late_small_split_ratio W hc hB hW hs X hε
  exact ⟨y, hy.le, hsmall.le⟩

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.split_dyadic_telescope
#print axioms CompactDualSpectrum.FloorIteration.split_dyadic_sum_bound
#print axioms CompactDualSpectrum.FloorIteration.split_dyadic_average_bound
#print axioms CompactDualSpectrum.FloorIteration.split_physical_scale_le_dyadic_average
#print axioms CompactDualSpectrum.FloorIteration.arbitrarily_late_small_split_ratio
#print axioms CompactDualSpectrum.FloorIteration.liminf_split_ratio_eq_zero
