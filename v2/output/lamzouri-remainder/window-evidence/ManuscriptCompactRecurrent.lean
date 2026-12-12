import ManuscriptRecurrentScales
import ManuscriptCompactCutoff
import ManuscriptCompactModes

noncomputable section
open CompactDualHeight MeasureTheory Filter Set Finset Asymptotics
open scoped Topology Asymptotics ContDiff

namespace CompactDualSpectrum.FloorIteration

private abbrev centered (x : ℝ) := (gaussianWFull x).re - (∫ y in Ioi 0, manuscriptWindow y)*x
private abbrev signed (x : ℝ) := 2*centered x - centered (2*x)

private theorem centered_cont : ContinuousOn centered (Ici 1) :=
  gaussianWFull_re_continuousOn_Ici_one.sub (continuousOn_const.mul continuousOn_id)
private theorem centered_growth : centered =O[atTop] fun x : ℝ ↦ x :=
  gaussianWFull_re_isBigO.sub ((isBigO_refl _ _).const_mul_left _)

private def dilationPrefix (z : ℂ) := ∫ t in Ico (1:ℝ) 2, (t:ℂ)^(z-1)*(centered t:ℂ)
private def signedContinuation (z : ℂ) :=
  2*gaussianWCenteredCont z - (2:ℂ)^(-z)*(gaussianWCenteredCont z - dilationPrefix z)

private theorem dilated_tail (H : ℝ → ℝ) (z : ℂ) :
    (∫ t in Ici (1:ℝ), (t:ℂ)^(z-1)*(H (2*t):ℂ)) =
      (2:ℂ)^(-z)*(∫ t in Ici (2:ℝ), (t:ℂ)^(z-1)*(H t:ℂ)) := by
  let T := fun (a : ℝ) (h : ℝ → ℝ) ↦ (Ici a).indicator (fun t ↦ (h t:ℂ))
  have ht (a : ℝ) (ha : 0 < a) (h : ℝ → ℝ) :
      mellin (T a h) z = ∫ t in Ici a, (t:ℂ)^(z-1)*(h t:ℂ) := by
    have he : (fun t : ℝ ↦ (t:ℂ)^(z-1) • T a h t) =
        (Ici a).indicator (fun t : ℝ ↦ (t:ℂ)^(z-1)*(h t:ℂ)) := by
      funext t
      by_cases hm : t ∈ Ici a <;> simp [T,hm,smul_eq_mul]
    rw [mellin,he,setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr _]
    exact fun t h ↦ ha.trans_le h
  have he : T 1 (fun t ↦ H (2*t)) = fun t ↦ T 2 H (2*t) := by
    funext t
    by_cases h : 1 ≤ t
    · simp [T,h,show 2 ≤ 2*t by linarith]
    · simp [T,h,show ¬2 ≤ 2*t by linarith]
  rw [← ht 1 (by norm_num), ← ht 2 (by norm_num),he,mellin_comp_mul_left _ _ (by norm_num)]
  simp

private theorem scaled_cont : ContinuousOn (fun x : ℝ ↦ centered (2*x)) (Ici 1) := by
  apply centered_cont.comp (continuous_const.mul continuous_id).continuousOn
  intro x hx
  change 1 ≤ 2*x
  linarith [mem_Ici.mp hx]

private theorem scaled_growth : (fun x : ℝ ↦ centered (2*x)) =O[atTop] fun x : ℝ ↦ x := by
  have ht := centered_growth.comp_tendsto (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  exact ht.trans ((isBigO_refl (fun x : ℝ ↦ x) atTop).const_mul_left 2)

private theorem signed_continuation_eq {z : ℂ} (hz : z.re < -1) :
    signedContinuation z = ∫ t in Ici (1:ℝ), (t:ℂ)^(z-1)*(signed t:ℂ) := by
  have hI := landau_mellin_tail_integrable (A := 1) le_rfl centered_cont centered_growth hz
  have hJ := landau_mellin_tail_integrable (A := 1) le_rfl scaled_cont scaled_growth hz
  have hcut := landau_mellin_tail_split (A := 2) (by norm_num) centered_cont centered_growth hz
  have he (t : ℝ) : (t:ℂ)^(z-1)*(signed t:ℂ) =
      2*((t:ℂ)^(z-1)*(centered t:ℂ)) - (t:ℂ)^(z-1)*(centered (2*t):ℂ) := by
    unfold signed
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub (hI.const_mul (2:ℂ)) hJ, dilated_tail]
  erw [MeasureTheory.integral_const_mul]
  change (∫ t in Ici (1:ℝ), _ ) = dilationPrefix z + _ at hcut
  rw [signedContinuation,gaussianWCenteredCont_eq_tail_one hz]
  change 2* (∫ t in Ici (1:ℝ), (t:ℂ)^(z-1)*(centered t:ℂ)) - _ = _
  rw [show (∫ t in Ici (1:ℝ), (t:ℂ)^(z-1)*(centered t:ℂ)) - dilationPrefix z =
    (∫ t in Ici (2:ℝ), (t:ℂ)^(z-1)*(centered t:ℂ)) by linear_combination hcut]
  rfl

private theorem signed_gaussian_small {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ x : ℝ, A ≤ x ∧ |signed x| ≤ ε * Real.sqrt x := by
  apply landau_recurrent_sqrt_small (B := signedContinuation)
    ((continuousOn_const.mul centered_cont).sub scaled_cont) ((centered_growth.const_mul_left 2).sub scaled_growth)
    _ (fun z hz ↦ signed_continuation_eq hz) hε hA
  intro r hr
  have hb := analyticAt_gaussianWCenteredCont (show r < 0 by linarith [hr.2])
  have hp : Differentiable ℂ dilationPrefix := landau_mellin_cutoff_differentiable (by norm_num) centered_cont
  have he : Differentiable ℂ (fun z : ℂ ↦ (2:ℂ)^(-z)) :=
    differentiable_neg.const_cpow (.inl (by norm_num))
  exact (analyticAt_const.mul hb).sub ((he.analyticAt _).mul (hb.sub (hp.analyticAt _)))

private theorem signed_eq (x : ℝ) : signed x =
    (gaussianDifference (fun t ↦ (manuscriptWindow t:ℂ)) x).re := by
  simp only [signed,centered,gaussianDifference,gaussianWFull,Complex.sub_re,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  ring

set_option maxHeartbeats 900000 in
/-- The same cofinal physical scales attain the prime-square bias for the
literal signed split-prime sum and its finite compact Fourier evaluation. -/
theorem manuscript_signed_compact_subsequence :
    ∃ u : ℕ → ℝ, StrictMono u ∧ Tendsto u atTop atTop ∧ (∀ n, 4 ≤ u n) ∧
      Tendsto (fun n ↦ splitDifference manuscriptWindow (u n)/Real.sqrt (u n)) atTop (𝓝 (Real.sqrt 2-2)) ∧
      Tendsto (fun n ↦ manuscriptCompactPrimeSum (u n)) atTop (𝓝 ((Real.sqrt 2-2 : ℝ):ℂ)) := by
  have hsmall (n : ℕ) := signed_gaussian_small (show 0 < 1/((n:ℝ)+1) by positivity)
    (show (1:ℝ) ≤ (n:ℝ)+4 by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose u hu he using hsmall
  have h4 (n : ℕ) : 4 ≤ u n := by linarith [hu n,Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun n ↦
    (by linarith [hu n] : (n:ℝ) ≤ u n)) tendsto_natCast_atTop_atTop
  have hG : Tendsto (fun n ↦ signed (u n)/Real.sqrt (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ ↦ abs_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have hpos : 0 < Real.sqrt (u n) := Real.sqrt_pos.mpr (by linarith [h4 n])
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    exact he n
  have hS : Tendsto (fun n ↦ splitDifference manuscriptWindow (u n)/Real.sqrt (u n)) atTop
      (𝓝 (Real.sqrt 2-2)) := by
    have H := hG.sub (manuscript_gaussian_signed_sub_split_bias.comp ht)
    rw [show (0:ℝ)-(2-Real.sqrt 2) = Real.sqrt 2-2 by ring] at H
    apply H.congr
    intro n
    dsimp only [Function.comp_apply]
    rw [signed_eq]
    ring
  have hF := (tendsto_manuscriptCompactPrimeSum_sub_normalized.comp ht).add
    ((Complex.continuous_ofReal.tendsto _).comp hS)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hF
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨u ∘ φ, hm, ht.comp hφ.tendsto_atTop, fun n ↦ h4 _, hS.comp hφ.tendsto_atTop, hF.comp hφ.tendsto_atTop⟩

private abbrev V := manuscriptDyadicWeight
private def slopeShape (t : ℝ) := t * deriv V t

private theorem v_smooth : ContDiff ℝ ∞ V := by
  unfold V manuscriptDyadicWeight
  have := manuscriptWindow_contDiff
  fun_prop

private theorem v_support : Function.support V ⊆ Icc (1/2) 4 := by
  intro y hy
  by_contra h
  have h₁ : manuscriptWindow y = 0 := by
    by_contra hw
    obtain ⟨a,b⟩ := manuscriptWindow_support hw
    exact h ⟨a.le,by linarith⟩
  have h₂ : manuscriptWindow (y/2) = 0 := by
    by_contra hw
    obtain ⟨a,b⟩ := manuscriptWindow_support hw
    exact h ⟨by linarith,by linarith⟩
  exact hy (by simp [V,manuscriptDyadicWeight,h₁,h₂])

private theorem slope_supp : Function.support slopeShape ⊆ Icc (1/2) 4 :=
  (Function.support_mul_subset_right id (deriv V)).trans
    (support_deriv_subset.trans (closure_minimal v_support isClosed_Icc))

private theorem slope_smooth : ContDiff ℝ ∞ slopeShape := by
  apply contDiff_id.mul
  exact ContDiff.deriv' (n := ∞) (by simpa using v_smooth)

private theorem slope_zero_mass : (∫ t in Ioi 0, slopeShape t) = 0 := by
  have hv : Integrable V := v_smooth.continuous.integrable_of_hasCompactSupport (compact_of_support_interval v_support)
  have hj : Integrable slopeShape := slope_smooth.continuous.integrable_of_hasCompactSupport (compact_of_support_interval slope_supp)
  have hk (t : ℝ) (_ : t ∈ Set.Ici (0:ℝ)) : HasDerivAt (fun t : ℝ ↦ t*V t) (V t+slopeShape t) t := by
    simpa only [one_mul,slopeShape] using
      (hasDerivAt_id t).fun_mul ((v_smooth.differentiable (by simp) t).hasDerivAt)
  have hzero : Tendsto (fun t : ℝ ↦ t*V t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (4:ℝ)] with t ht
    rw [show V t = 0 from Function.notMem_support.mp fun h ↦ ht.not_ge (v_support h).2,mul_zero]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hk (hv.add hj).integrableOn hzero
  rw [integral_add hv.integrableOn hj.integrableOn,manuscript_dyadic_mass_zero,zero_add,zero_mul,sub_zero] at h
  exact h

/-- Smoothness, support and the vanishing first derivative moment of the signed
weight used in partial summation. -/
theorem manuscript_dyadic_derivative_data :
    ContDiff ℝ ∞ manuscriptDyadicWeight ∧
    Function.support manuscriptDyadicWeight ⊆ Icc (1/2) 4 ∧
    (∫ t in Ioi 0, t * deriv manuscriptDyadicWeight t) = 0 :=
  ⟨v_smooth, v_support, slope_zero_mass⟩

private def weightedSum (N : ℕ) (ψ : ℝ → ℝ) (x : ℝ) := ∑ p ∈ PrimeTorus.splitPrimes N, 2*Real.log p*ψ (p/x)

private theorem weightedSum_extend {ψ : ℝ → ℝ} (hs : Function.support ψ ⊆ Icc (1/2) 4)
    {y T : ℝ} (hy : 0 < y) (hT : 4*y ≤ T) :
    weightedSum ⌊4*y⌋₊ ψ y = weightedSum ⌊T⌋₊ ψ y := by
  apply sum_subset
  · intro p hp
    obtain ⟨hm, hs'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans (Nat.floor_mono hT)⟩,hs'⟩
  · intro p hp hnot
    obtain ⟨hm,hs'⟩ := mem_filter.mp hp
    have hw : ψ (p/y) = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,
        Nat.le_floor ((div_le_iff₀ hy).mp (hs hn).2)⟩,hs'⟩)
    rw [hw,mul_zero]

private theorem manuscript_split_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (splitDifference manuscriptWindow) (-(weightedSum ⌊4*x⌋₊ slopeShape x)/x) x := by
  let N := ⌊8*x⌋₊
  have hl : splitDifference manuscriptWindow =ᶠ[𝓝 x] weightedSum N V := by
    filter_upwards [lt_mem_nhds hx,gt_mem_nhds (show x < 2*x by linarith)] with y hy0 hy
    rw [manuscript_split_sum]
    exact weightedSum_extend v_support hy0 (by linarith)
  have hcut := weightedSum_extend slope_supp hx (show 4*x ≤ 8*x by linarith)
  have hterm (p : ℕ) : HasDerivAt (fun y : ℝ ↦ 2*Real.log p*V (p/y))
      (-(2*Real.log p*slopeShape (p/x))/x) x := by
    have hi := (hasDerivAt_const x (p:ℝ)).fun_div (hasDerivAt_id x) hx.ne'
    have h := (((v_smooth.differentiable (by simp) _).hasDerivAt.comp x hi).const_mul (2*Real.log p))
    convert h using 1
    dsimp only [slopeShape,id_eq]
    field_simp
    ring
  rw [hcut]
  apply HasDerivAt.congr_of_eventuallyEq _ hl
  convert HasDerivAt.fun_sum (u := PrimeTorus.splitPrimes N) (fun p _ ↦ hterm p) using 1
  dsimp only [weightedSum,N]
  rw [←sum_neg_distrib, sum_div]

/-- The derivative of the actual signed split-prime count tends to zero.
Its logarithmic derivative window integrates to zero. -/
theorem manuscript_signed_derivative_tendsto_zero :
    Tendsto (deriv (splitDifference manuscriptWindow)) atTop (𝓝 0) := by
  have h := (tendsto_smooth_split_prime_sum slope_smooth slope_supp).const_mul (-2:ℝ)
  rw [slope_zero_mass,mul_zero,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [(manuscript_split_hasDerivAt hx).deriv]
  unfold weightedSum
  rw [show (∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, 2*Real.log p*slopeShape (p/x)) =
      2*(∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, Real.log p*slopeShape (p/x)) by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_assoc ..]
  ring


private abbrev bias := Real.sqrt 2-2
private def corrected (x : ℝ) := splitDifference manuscriptWindow x-bias*Real.sqrt x

private theorem corrected_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt corrected (deriv (splitDifference manuscriptWindow) x - bias*(1/(2*Real.sqrt x))) x :=
  (manuscript_split_hasDerivAt hx).differentiableAt.hasDerivAt.sub ((Real.hasDerivAt_sqrt hx.ne').const_mul bias)

private theorem corrected_deriv_limit : Tendsto (deriv corrected) atTop (𝓝 0) := by
  have h := Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul (bias/2)
  have H := manuscript_signed_derivative_tendsto_zero.sub h
  rw [mul_zero,sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [(corrected_deriv hx).deriv]
  simp only [Pi.inv_apply]
  ring

/-- On one strictly increasing sequence, both the arithmetic value and the
finite compact Fourier sum approach the same bias uniformly on intervals
of length L times the square root, for every fixed L. -/
theorem manuscript_compact_recurrent_intervals :
    ∃ u : ℕ → ℝ, StrictMono u ∧ Tendsto u atTop atTop ∧ (∀ n, 4 ≤ u n) ∧
      ∀ L : ℝ, 0 ≤ L → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ y ∈ Icc (u n) (u n+L*Real.sqrt (u n)),
          |splitDifference manuscriptWindow y/Real.sqrt y-(Real.sqrt 2-2)| < ε ∧
          ‖manuscriptCompactPrimeSum y-((Real.sqrt 2-2:ℝ):ℂ)‖ < ε := by
  obtain ⟨u,hu,ht,h4,hS,_⟩ := manuscript_signed_compact_subsequence
  refine ⟨u,hu,ht,h4,fun L hL ε hε ↦ ?_⟩
  let η := ε/(4*(L+1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hd := corrected_deriv_limit.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < η by simpa using hη))
  have hf := tendsto_manuscriptCompactPrimeSum_sub_normalized.norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < ε/4 by simpa using (show (0:ℝ) < ε/4 by positivity)))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hd.and hf)
  have hcenter := (Metric.tendsto_nhds.mp hS (ε/4) (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop T),hcenter] with n hn hmid
  set x := u n
  have hx : 0 < x := by dsimp [x]; linarith [h4 n]
  have hsx := Real.sqrt_pos.mpr hx
  have hsmall : |corrected x| < ε/4*Real.sqrt x := by
    rw [← div_lt_iff₀ hsx, ← abs_of_pos hsx, ← abs_div]
    change |(splitDifference manuscriptWindow x-bias*Real.sqrt x)/Real.sqrt x| < _
    rw [sub_div,mul_div_cancel_right₀ _ hsx.ne']
    exact hmid
  intro y hy
  have hy0 := hx.trans_le hy.1
  have hsy := Real.sqrt_pos.mpr hy0
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := corrected) (f' := deriv corrected) (a := x) (b := y) (C := η)
    (fun w hw ↦ (corrected_deriv (hx.trans_le hw.1)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun w hw ↦ (hT w (hn.trans hw.1)).1.le) y (right_mem_Icc.mpr hy.1)
  have hincr : |corrected y-corrected x| ≤ ε/4*Real.sqrt x := by
    refine he.trans ?_
    calc
      _ ≤ η*(L*Real.sqrt x) := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hη.le
      _ ≤ η*((L+1)*Real.sqrt x) := by gcongr; linarith
      _ = _ := by dsimp [η]; field_simp
  have hsyAbs : |corrected y| < ε/2*Real.sqrt y := by
    have htri : |corrected y| ≤ |corrected y-corrected x| + |corrected x| := by
      simpa using abs_sub_le (corrected y) (corrected x) 0
    have hroot := Real.sqrt_le_sqrt hy.1
    nlinarith [mul_le_mul_of_nonneg_left hroot hε.le]
  have hys : |splitDifference manuscriptWindow y/Real.sqrt y-bias| < ε/2 := by
    have H := (div_lt_iff₀ hsy).mpr hsyAbs
    rw [← abs_of_pos hsy,← abs_div] at H
    unfold corrected at H
    rwa [sub_div,mul_div_cancel_right₀ _ hsy.ne'] at H
  refine ⟨hys.trans (by linarith),?_⟩
  have hcut := (hT y (hn.trans hy.1)).2
  have htriangle := dist_triangle (manuscriptCompactPrimeSum y)
    ((splitDifference manuscriptWindow y/Real.sqrt y:ℝ):ℂ) ((bias:ℝ):ℂ)
  simp only [dist_eq_norm, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at htriangle
  linarith

set_option maxHeartbeats 900000 in
/-- Integer-square sampling retains the sharp signed prime-square bias. -/
theorem manuscript_compact_recurrent_square_subsequence :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ manuscriptCompactPrimeSum ((k n:ℝ)^2)) atTop (𝓝 ((Real.sqrt 2-2:ℝ):ℂ)) := by
  obtain ⟨u,_,hu,h4,h⟩ := manuscript_compact_recurrent_intervals
  let k := fun n : ℕ ↦ ⌈Real.sqrt (u n)⌉₊
  have hkt : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp hu)
  have hk (n : ℕ) : ((k n:ℝ)^2) ∈ Icc (u n) (u n+3*Real.sqrt (u n)) := by
    have hx : 0 ≤ u n := by linarith [h4 n]
    have hr := Real.sq_sqrt hx
    have hl := Nat.le_ceil (Real.sqrt (u n))
    have hh := Nat.ceil_lt_add_one (Real.sqrt_nonneg (u n))
    have hs : 1 ≤ Real.sqrt (u n) := (Real.le_sqrt (by norm_num) hx).mpr (by linarith [h4 n])
    dsimp only [k]
    constructor
    · nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg (u n)) hl]
    · nlinarith [mul_self_lt_mul_self (Nat.cast_nonneg ⌈Real.sqrt (u n)⌉₊) hh]
  have hF : Tendsto (fun n ↦ manuscriptCompactPrimeSum ((k n:ℝ)^2)) atTop (𝓝 ((bias:ℝ):ℂ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h 3 (by norm_num) ε hε] with n hn
    rw [dist_eq_norm]
    exact (hn ((k n:ℝ)^2) (hk n)).2
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop hkt
  exact ⟨k ∘ φ,hm,hkt.comp hφ.tendsto_atTop,hF.comp hφ.tendsto_atTop⟩


private def radialSigned (r : ℝ) :=
  splitDifference manuscriptWindow (r^2)/r

private theorem radial_signed_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt radialSigned (2*deriv (splitDifference manuscriptWindow) (r^2) -
      splitDifference manuscriptWindow (r^2)/(r^2)) r := by
  have hd := ((manuscript_split_hasDerivAt (x := r^2) (by positivity)).differentiableAt.hasDerivAt.comp r
    (hasDerivAt_pow 2 r)).fun_div (hasDerivAt_id r) hr.ne'
  convert hd using 1
  dsimp only [id_eq]
  norm_num
  field_simp

private theorem radial_derivative_limit : Tendsto (deriv radialSigned) atTop (𝓝 0) := by
  have hs : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := (tendsto_pow_atTop_iff).mpr (by decide)
  have H := ((manuscript_signed_derivative_tendsto_zero.comp hs).const_mul 2).sub
    (tendsto_manuscript_split_div.comp hs)
  rw [mul_zero,sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (radial_signed_deriv hr).deriv.symm

/-- The normalized signed sum in square-root coordinates is differentiable at
positive radii and its derivative tends to zero. -/
theorem manuscript_signed_radial_derivative :
    (∀ r : ℝ, 0 < r → DifferentiableAt ℝ (fun s : ℝ ↦ splitDifference manuscriptWindow (s^2)/s) r) ∧
    Tendsto (deriv (fun s : ℝ ↦ splitDifference manuscriptWindow (s^2)/s)) atTop (𝓝 0) :=
  ⟨fun _ hr ↦ (radial_signed_deriv hr).differentiableAt, radial_derivative_limit⟩

private theorem radial_ceiling_error :
    Tendsto (fun r : ℝ ↦ radialSigned ⌈r⌉₊ - radialSigned r) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := radial_derivative_limit.norm.eventually
    (gt_mem_nhds (show ‖(0:ℝ)‖ < ε/2 by simpa using half_pos hε))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with r hrT hr
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := radialSigned) (f' := deriv radialSigned) (a := r) (b := (⌈r⌉₊:ℝ)) (C := ε/2)
    (fun w hw ↦ (radial_signed_deriv (hr.trans_le hw.1)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun w hw ↦ (hT w (hrT.trans hw.1)).le) (⌈r⌉₊:ℝ) (right_mem_Icc.mpr (Nat.le_ceil _))
  rw [dist_zero_right]
  refine H.trans_lt ?_
  have hh := Nat.ceil_lt_add_one hr.le
  nlinarith [mul_lt_mul_of_pos_left (show (⌈r⌉₊:ℝ)-r < 1 by linarith) (half_pos hε)]

private theorem compact_radial_error :
    Tendsto (fun r : ℝ ↦ manuscriptCompactPrimeSum (r^2) - (radialSigned r:ℂ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := (tendsto_pow_atTop_iff).mpr (by decide)
  apply (tendsto_manuscriptCompactPrimeSum_sub_normalized.comp hs).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  dsimp only [Function.comp_apply,radialSigned]
  rw [Real.sqrt_sq hr]

/-- Across all large real scales, replacing a scale by the next integer
square changes the actual finite compact sum by a quantity tending to zero. -/
theorem manuscript_compact_ceiling_square_error :
    Tendsto (fun x : ℝ ↦ manuscriptCompactPrimeSum ((⌈Real.sqrt x⌉₊:ℝ)^2) -
      manuscriptCompactPrimeSum x) atTop (𝓝 0) := by
  have hceil : Tendsto (fun r : ℝ ↦ (⌈r⌉₊:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  have hR := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp radial_ceiling_error
  have hh := ((compact_radial_error.comp hceil).add hR).sub compact_radial_error
  simp only [Complex.ofReal_zero,zero_add,sub_zero] at hh
  apply (hh.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_sub,Real.sq_sqrt hx]
  ring

/-- Uniform boundedness on a tail of the physical scales is equivalent to
uniform boundedness on a tail of integer squares. -/
theorem manuscript_compact_bounded_tail_iff_integer_squares :
    (∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ‖manuscriptCompactPrimeSum x‖ ≤ C) ↔
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖manuscriptCompactPrimeSum ((n:ℝ)^2)‖ ≤ C := by
  have hs : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := (tendsto_pow_atTop_iff).mpr (by decide)
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,(hs.comp tendsto_natCast_atTop_atTop).eventually hC⟩
  · rintro ⟨C,hC⟩
    have he := manuscript_compact_ceiling_square_error.norm.eventually
      (gt_mem_nhds (show ‖(0:ℂ)‖ < (1:ℝ) by norm_num))
    refine ⟨C+1,?_⟩
    filter_upwards [(tendsto_nat_ceil_atTop.comp Real.tendsto_sqrt_atTop).eventually hC,he] with x hx hx'
    have h := norm_le_norm_sub_add (manuscriptCompactPrimeSum x) (manuscriptCompactPrimeSum ((⌈Real.sqrt x⌉₊:ℝ)^2))
    rw [norm_sub_rev] at h
    simpa only [add_comm] using h.trans (add_le_add hx'.le hx)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_signed_compact_subsequence

#print axioms CompactDualSpectrum.FloorIteration.manuscript_signed_derivative_tendsto_zero
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_recurrent_intervals
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_recurrent_square_subsequence

#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_ceiling_square_error
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_bounded_tail_iff_integer_squares
