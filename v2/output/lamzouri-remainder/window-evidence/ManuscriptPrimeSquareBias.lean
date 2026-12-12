import ManuscriptSplitDensity

noncomputable section
open MeasureTheory Filter Set Finset ArithmeticFunction
open scoped Topology ContDiff LSeries.notation Asymptotics

namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight ArithmeticFunction.vonMangoldt

private def squarePacket (t : ℝ) : ℝ := if 0 < t then manuscriptWindow (t ^ 2) else 0

private theorem sq_supp : Function.support squarePacket ⊆ Set.Icc (1/2) 2 := by
  intro t ht
  by_cases h : 0 < t
  · have hn : manuscriptWindow (t^2) ≠ 0 := by simpa [Function.mem_support, squarePacket,h] using ht
    obtain ⟨h₁,h₂⟩ := manuscriptWindow_support hn
    constructor
    · by_contra! H
      nlinarith [mul_self_le_mul_self h.le H.le]
    · by_contra! H
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) H.le]
  · exact False.elim (ht (by simp [squarePacket,h]))

private theorem sq_smooth : ContDiff ℝ ∞ squarePacket := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : 0 < t
  · have H : ContDiff ℝ ∞ (fun y : ℝ ↦ manuscriptWindow (y^2)) :=
      manuscriptWindow_contDiff.comp (contDiff_id.pow 2)
    exact H.contDiffAt.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with y hy
      simp [squarePacket,hy])
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show t < 1/2 by linarith)] with y hy
    exact Function.notMem_support.mp fun h ↦ (not_lt_of_ge (sq_supp h).1) hy

private theorem sq_mass : (∫ u in Set.Ioi 0, squarePacket u) = 1/2 := by
  have h0 : boxResponse 0 = 1 := by simpa using (packetLaw_laplace 0 (by norm_num)).symm
  have hM := manuscriptWindow_mellin (s := (1:ℂ)/2) (by norm_num)
  rw [sub_self, h0, one_pow] at hM
  have h := mellin_comp_rpow (fun t : ℝ ↦ (manuscriptWindow t : ℂ)) 1 (2:ℝ)
  have hi : (∫ u in Set.Ioi 0, (squarePacket u : ℂ)) =
      mellin (fun t : ℝ ↦ (manuscriptWindow (t^(2:ℝ)) : ℂ)) 1 := by
    simp only [mellin,sub_self,Complex.cpow_zero,one_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp [squarePacket,show 0 < u from hu]
  rw [integral_complex_ofReal, h] at hi
  norm_num [hM, Complex.real_smul] at hi
  have hr := congrArg Complex.re hi
  change (∫ u in Set.Ioi 0, squarePacket u) = (1 / 2 : ℝ) * 1 - 0 * 0 at hr
  linarith

private theorem full_wi : IsWienerIkehara (fun n ↦ vonMangoldt n) (Real.log 4+4) 1
    (LFunctionResidueClassAux (1 : ZMod 1)) := by
  have he : residueClass (1 : ZMod 1) = fun n ↦ vonMangoldt n := by
    funext n
    simp [residueClass,Subsingleton.elim (n : ZMod 1) 1]
  refine ⟨fun _ ↦ vonMangoldt_nonneg, ?_, continuousOn_LFunctionResidueClassAux _, ?_⟩
  · intro n
    refine (le_trans ?_ (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)))
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_range.mp hi).le⟩
    · exact fun _ _ _ ↦ vonMangoldt_nonneg
  · have h := eqOn_LFunctionResidueClassAux (a := (1 : ZMod 1)) isUnit_one
    simpa [he] using h

private def primeSquareSum (y : ℝ) : ℝ :=
  2 * ∑ p ∈ Finset.Ioc 0 ⌊2*y⌋₊ with Nat.Prime p, Real.log p * squarePacket (p/y)

private def fullSquareSum (y : ℝ) : ℝ := ∑' n : ℕ, vonMangoldt n * squarePacket (n/y)

private theorem fullSquareSum_eq {y : ℝ} (hy : 0 < y) :
    fullSquareSum y = ∑ n ∈ Finset.Ioc 0 ⌊2*y⌋₊, vonMangoldt n * squarePacket (n/y) := by
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · simp [hz]
  · have hw : squarePacket (n/y) = 0 := by
      by_contra hw
      exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz,
        Nat.le_floor ((div_le_iff₀ hy).mp (sq_supp hw).2)⟩)
    rw [hw, mul_zero]

private theorem compare_primeSquareSum {y : ℝ} (hy : 2 ≤ y) :
    |2 * fullSquareSum y - primeSquareSum y| ≤ 1792 * Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  let S := Finset.Ioc 0 ⌊2*y⌋₊
  let F := fun n : ℕ ↦ vonMangoldt n * squarePacket (n/y)
  have hsplit := sum_filter_add_sum_filter_not S Nat.Prime F
  have hp : primeSquareSum y = 2 * ∑ p ∈ S with Nat.Prime p, F p := by
    unfold primeSquareSum
    congr 1
    exact sum_congr rfl fun p hp ↦ by simp [F,vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [fullSquareSum_eq hy0, hp]
  change |2 * (∑ n ∈ S, F n) - _| ≤ _
  rw [← hsplit, mul_add, add_sub_cancel_left]
  have he : 0 ≤ ∑ n ∈ S with ¬n.Prime, F n := by
    apply sum_nonneg
    intro n _
    apply mul_nonneg vonMangoldt_nonneg
    dsimp only [squarePacket]
    split_ifs <;> first | exact manuscriptWindow_nonneg _ | exact le_rfl
  rw [abs_of_nonneg (mul_nonneg (by norm_num) he)]
  have h1 : ∑ n ∈ S with ¬n.Prime, F n ≤ 32 * (Chebyshev.psi (2*y) - Chebyshev.theta (2*y)) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Finset.mul_sum]
    apply sum_le_sum
    intro n _
    dsimp only [F, squarePacket]
    split_ifs <;> first
      | exact (mul_le_mul_of_nonneg_left (manuscriptWindow_le_thirtyTwo _) vonMangoldt_nonneg).trans_eq (mul_comm ..)
      | simp [vonMangoldt_nonneg]
  have h2 := psi_sub_theta_le_fourteen_sqrt (Y := 2*y) (by linarith)
  have h3 : Real.sqrt (2*y) ≤ 2 * Real.sqrt y := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith

private theorem primeSquareSum_div_tendsto_one :
    Tendsto (fun y : ℝ ↦ primeSquareSum y / y) atTop (𝓝 1) := by
  have ht := closure_minimal sq_supp isClosed_Icc
  have h := WienerIkehara.tendsto_sum_div_smooth_real full_wi sq_smooth
    (compact_of_support_interval sq_supp) (fun u hu ↦ lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (ht hu).1)
  have hfull : Tendsto (fun y : ℝ ↦ 2*(fullSquareSum y/y)) atTop (𝓝 1) := by
    rw [sq_mass] at h
    convert h.const_mul 2 using 1
    norm_num
  have herr : Tendsto (fun y : ℝ ↦ (2 * fullSquareSum y-primeSquareSum y)/y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul (1792:ℝ)
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) _ (by simpa using hh)
    filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    rw [abs_div,abs_of_pos hy0,div_le_iff₀ hy0]
    refine (compare_primeSquareSum hy).trans_eq ?_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hy0)]
    nlinarith [Real.sq_sqrt hy0.le]
  convert hfull.sub herr using 1
  · ext
    ring
  · norm_num

/-- The unsigned von Mangoldt window in the progression one modulo four, with
the factor two matching the ordinary split-prime count. -/
def manuscriptProgressionWindow (x : ℝ) : ℝ :=
  2 * ∑' n : ℕ, residueClass (1 : ZMod 4) n * manuscriptWindow (n/x)

private def termAt (x : ℝ) (n : ℕ) : ℝ :=
  2 * (residueClass (1 : ZMod 4) n * manuscriptWindow (n/x))

private def powerSlice (x : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊(4*x)^((1:ℝ)/k)⌋₊ with p.Prime, termAt x (p^k)

private theorem sum_slices {x : ℝ} (hx : 0 < x) :
    manuscriptProgressionWindow x =
      ∑ k ∈ Finset.Icc 1 ⌊Real.log (4*x) / Real.log 2⌋₊, powerSlice x k := by
  unfold powerSlice
  rw [← Chebyshev.sum_PrimePow_eq_sum_sum (termAt x) (by positivity : 0 ≤ 4*x)]
  unfold manuscriptProgressionWindow
  rw [← tsum_mul_left]
  apply tsum_eq_sum
  intro n hn
  by_cases hp : IsPrimePow n
  · have hzero : manuscriptWindow (n/x) = 0 := by
      by_contra hw
      have hB := (div_le_iff₀ hx).mp (manuscriptWindow_support hw).2
      exact hn (mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_floor (by linarith)⟩,hp⟩)
    simp [hzero]
  · have hR : residueClass (1 : ZMod 4) n = 0 :=
      le_antisymm ((residueClass_le _ _).trans_eq (vonMangoldt_eq_zero_iff.mpr hp)) (residueClass_nonneg _ n)
    simp [hR]

private theorem slice_one {x : ℝ} (hx : 0 < x) :
    powerSlice x 1 = splitWindow manuscriptWindow x := by
  rw [splitWindow_eq_of_cutoff _ manuscriptWindow_support hx (show 2*x ≤ 4*x by linarith)]
  unfold powerSlice PrimeTorus.primeSum
  simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one]
  have hset : PrimeTorus.splitPrimes ⌊4*x⌋₊ =
      ((Finset.Ioc 0 ⌊4*x⌋₊).filter Nat.Prime).filter (fun p ↦ p % 4 = 1) := by
    ext
    simp [PrimeTorus.splitPrimes,and_assoc]
  rw [hset]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  have hm : (p : ZMod 4) = 1 ↔ p%4=1 := by
    rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast, ZMod.val_one_eq_one_mod]
  simp [termAt,residueClass,Set.indicator_apply,hm,(mem_filter.mp hp).2,vonMangoldt_apply_prime,mul_assoc]

private theorem slice_two {x : ℝ} (hx : 8 ≤ x) :
    powerSlice x 2 = primeSquareSum (Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  unfold powerSlice primeSquareSum
  rw [Nat.cast_ofNat, ←Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num only [Real.sqrt_eq_iff_mul_self_eq_of_pos]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  have hP : p.Prime := (mem_filter.mp hp).2
  have hp0 : (0:ℝ) < p := by exact_mod_cast hP.pos
  have he : ((p:ℝ)/Real.sqrt x)^2 = (p:ℝ)^2/x := by rw [div_pow,Real.sq_sqrt hx0.le]
  dsimp only [termAt,squarePacket]
  rw [if_pos (div_pos hp0 (Real.sqrt_pos.mpr hx0)), he, Nat.cast_pow]
  by_cases htwo : p = 2
  · subst p
    have hw : manuscriptWindow ((2:ℝ)^2/x) = 0 := by
      by_contra hw
      have := (lt_div_iff₀ hx0).mp (manuscriptWindow_support hw).1
      norm_num at this
      linarith
    simp [hw]
  · obtain ⟨a,ha⟩ := hP.odd_of_ne_two htwo
    have hmod : ((p^2 : ℕ) : ZMod 4) = 1 := by
      rw [ha]
      push_cast
      calc
        _ = (4 : ZMod 4)*a^2+4*a+1 := by ring
        _ = 1 := by rw [show (4:ZMod 4)=0 by decide]; ring
    simp [residueClass, hmod,
      vonMangoldt_apply_pow (n := p) (k := 2) (by decide),vonMangoldt_apply_prime hP]

private theorem slice_nonneg (x : ℝ) (k : ℕ) : 0 ≤ powerSlice x k := by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (by norm_num) (mul_nonneg (residueClass_nonneg _ _) (manuscriptWindow_nonneg _))

private theorem slice_le_cuberoot {x : ℝ} (hx : 8 ≤ x) {k : ℕ} (hk : 3 ≤ k) :
    powerSlice x k ≤ 64 * Real.log 4 * (4*x)^((1:ℝ)/3) := by
  have hY : 1 ≤ 4*x := by linarith
  calc
    _ ≤ 64 * Chebyshev.theta ((4*x)^((1:ℝ)/k)) := by
      rw [Chebyshev.theta,Finset.mul_sum]
      apply sum_le_sum
      intro p hp
      have hP := (mem_filter.mp hp).2
      have hM := residueClass_le (1 : ZMod 4) (p^k)
      rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hP] at hM
      unfold termAt
      have := mul_le_mul_of_nonneg_left (manuscriptWindow_le_thirtyTwo ((p^k:ℕ)/x))
        (residueClass_nonneg (1:ZMod 4) (p^k))
      nlinarith
    _ ≤ 64 * (Real.log 4 * (4*x)^((1:ℝ)/k)) := by
      gcongr
      exact Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg (by linarith) _)
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      · exact hY
      · exact_mod_cast hk

/-- After the ordinary-prime and square contributions are removed, all higher
prime powers contribute at most an explicit multiple of `(4x)^(5/12)`. -/
private theorem progression_sub_prime_square {x : ℝ} (hx : 8 ≤ x) :
    |manuscriptProgressionWindow x - splitWindow manuscriptWindow x -
      primeSquareSum (Real.sqrt x)| ≤ 1536 * (4*x)^((5:ℝ)/12) := by
  let Y := 4*x
  let m := ⌊Real.log Y / Real.log 2⌋₊
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hY0 : 0 < Y := by linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hm : 2 ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    norm_num only [Nat.cast_ofNat]
    rw [←hl4]
    apply Real.log_le_log (by norm_num)
    dsimp [Y]
    linarith
  have hset : Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) := by
    ext k
    simp
    omega
  have h1 : manuscriptProgressionWindow x = powerSlice x 1 + (powerSlice x 2 +
      ∑ k ∈ Finset.Icc 3 m, powerSlice x k) := by
    rw [sum_slices (by linarith)]
    change (∑ k ∈ Finset.Icc 1 m, powerSlice x k) = _
    rw [hset, sum_insert (by simp), sum_insert (by simp)]
  rw [slice_one (by linarith), slice_two hx] at h1
  rw [show manuscriptProgressionWindow x - splitWindow manuscriptWindow x - primeSquareSum (Real.sqrt x)
      = ∑ k ∈ Finset.Icc 3 m, powerSlice x k by linarith,
    abs_of_nonneg (sum_nonneg fun _ _ ↦ slice_nonneg ..)]
  have hc : ((Finset.Icc 3 m).card : ℝ) ≤ Real.log Y / Real.log 2 := by
    apply le_trans _ (Nat.floor_le (div_nonneg (Real.log_nonneg hY) (Real.log_nonneg (by norm_num))))
    norm_cast
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ k ∈ Finset.Icc 3 m, 64 * Real.log 4 * Y^((1:ℝ)/3) :=
      sum_le_sum fun k hk ↦ slice_le_cuberoot hx (mem_Icc.mp hk).1
    _ = ((Finset.Icc 3 m).card : ℝ) * (64 * Real.log 4 * Y^((1:ℝ)/3)) := by simp
    _ ≤ (Real.log Y / Real.log 2) * (64 * Real.log 4 * Y^((1:ℝ)/3)) := by
      gcongr
    _ = 128 * Real.log Y * Y^((1:ℝ)/3) := by
      rw [hl4]; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]; ring
    _ ≤ 128 * (Y^((1:ℝ)/12) / (1/12)) * Y^((1:ℝ)/3) := by
      gcongr
      exact Real.log_le_rpow_div hY0.le (by norm_num)
    _ = _ := by
      rw [show (5:ℝ)/12 = 1/12+1/3 by norm_num,Real.rpow_add hY0]
      dsimp only [Y]
      ring

/-- The higher prime powers in the unsigned progression count have leading
term exactly the square root of the physical scale. -/
theorem manuscript_prime_power_bias :
    Tendsto (fun x : ℝ ↦ (manuscriptProgressionWindow x - splitWindow manuscriptWindow x) /
        Real.sqrt x) atTop (𝓝 1) := by
  have hmain := primeSquareSum_div_tendsto_one.comp Real.tendsto_sqrt_atTop
  have hrem : Tendsto (fun x : ℝ ↦ (manuscriptProgressionWindow x - splitWindow manuscriptWindow x -
      primeSquareSum (Real.sqrt x))/Real.sqrt x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/12)).const_mul
      (1536*(4:ℝ)^((5:ℝ)/12))
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) _ (by simpa using hh)
    filter_upwards [eventually_ge_atTop (8:ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr hx0),div_le_iff₀ (Real.sqrt_pos.mpr hx0)]
    refine (progression_sub_prime_square hx).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hx0.le, Real.sqrt_eq_rpow]
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hx0]
    norm_num
  convert hmain.add hrem using 1
  · ext x
    dsimp only [Function.comp_apply]
    ring
  · simp

private theorem doubled_progression_difference {x : ℝ} (hx : 0 < x) :
    2 * manuscriptResidueWindow x =
      2 * manuscriptProgressionWindow x - manuscriptProgressionWindow (2*x) := by
  let f := fun y : ℝ ↦ fun n : ℕ ↦ residueClass (1 : ZMod 4) n * manuscriptWindow (n/y)
  have hsum {y : ℝ} (hy : 0 < y) : Summable (f y) := by
    obtain ⟨N,hN⟩ := exists_nat_ge (2*y)
    apply summable_of_hasFiniteSupport <| (Set.finite_Iic N).subset ?_
    intro n hn
    change _ * _ ≠ 0 at hn
    have hi := (manuscriptWindow_support (right_ne_zero_of_mul hn)).2
    have hle : (n:ℝ) ≤ N := ((div_le_iff₀ hy).mp hi).trans hN
    exact_mod_cast hle
  have hrep (n : ℕ) : residueClass (1 : ZMod 4) n * manuscriptDyadicWeight (n/x) =
      2 * f x n - f (2*x) n := by
    simp only [manuscriptDyadicWeight,f,div_div, mul_comm x 2]
    ring
  simp only [manuscriptResidueWindow, manuscriptProgressionWindow, hrep]
  rw [((hsum hx).mul_left 2).tsum_sub (hsum (show 0 < 2*x by positivity)), tsum_mul_left]
  dsimp only [f]
  ring

/-- The leading prime-power contribution to the adjacent-scale frequency-one
sum is `(2 - √2) * √x`. -/
theorem manuscript_signed_prime_power_bias :
    Tendsto (fun x : ℝ ↦ (2 * manuscriptResidueWindow x - splitDifference manuscriptWindow x) /
        Real.sqrt x) atTop (𝓝 (2 - Real.sqrt 2)) := by
  have h := manuscript_prime_power_bias
  have hd := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have H := (h.const_mul 2).sub (hd.const_mul (Real.sqrt 2))
  simp only [mul_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [doubled_progression_difference hx]
  have hs : splitDifference manuscriptWindow x =
      2 * splitWindow manuscriptWindow x - splitWindow manuscriptWindow (2*x) := by
    rw [splitWindow_eq_of_cutoff _ manuscriptWindow_support hx (show 2*x ≤ 4*x by linarith),
      splitWindow_eq_of_cutoff _ manuscriptWindow_support (show 0 < 2*x by positivity)
        (show 2*(2*x) ≤ 4*x by linarith)]
    rfl
  dsimp only [Function.comp_apply,id_eq]
  rw [hs, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx),ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))]
  ring

/-- The ordinary odd-prime-square contribution, expressed on the physical
scale `x`. For `x ≥ 8` the prime `2` has zero weight. -/
def manuscriptPrimeSquares (x : ℝ) : ℝ :=
  2 * ∑ p ∈ Finset.Ioc 0 ⌊2 * Real.sqrt x⌋₊ with p.Prime,
    Real.log p * manuscriptWindow ((p:ℝ)^2/x)

private theorem manuscriptPrimeSquares_eq {x : ℝ} (hx : 0 < x) :
    manuscriptPrimeSquares x = primeSquareSum (Real.sqrt x) := by
  unfold manuscriptPrimeSquares primeSquareSum
  congr 1
  apply sum_congr rfl
  intro p hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  simp [squarePacket,div_pos hp0 (Real.sqrt_pos.mpr hx), div_pow, Real.sq_sqrt hx.le]

/-- The explicit error after deleting all first powers and all prime squares. -/
theorem manuscript_prime_power_remainder {x : ℝ} (hx : 8 ≤ x) :
    |manuscriptProgressionWindow x - splitWindow manuscriptWindow x - manuscriptPrimeSquares x|
      ≤ 1536 * (4*x)^((5:ℝ)/12) := by
  rw [manuscriptPrimeSquares_eq (by linarith)]
  exact progression_sub_prime_square hx

/-- Prime squares alone supply one square root of bias asymptotically. -/
theorem manuscript_prime_squares_asymptotic :
    Tendsto (fun x : ℝ ↦ manuscriptPrimeSquares x / Real.sqrt x) atTop (𝓝 1) := by
  apply (primeSquareSum_div_tendsto_one.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [manuscriptPrimeSquares_eq hx]
  rfl

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_prime_power_remainder
#print axioms CompactDualSpectrum.FloorIteration.manuscript_prime_squares_asymptotic
#print axioms CompactDualSpectrum.FloorIteration.manuscript_prime_power_bias
#print axioms CompactDualSpectrum.FloorIteration.manuscript_signed_prime_power_bias
