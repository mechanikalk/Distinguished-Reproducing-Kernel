import ManuscriptCompactRecurrent

noncomputable section
open CompactDualHeight MeasureTheory Filter Set
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

private abbrev D := ∫ y in Ioi 0, manuscriptWindow y
private abbrev P := splitWindow manuscriptWindow
private def E (r : ℝ) := manuscriptPrimeError (r^2)/r
private abbrev Q (r : ℝ) := splitDifference manuscriptWindow (r^2)/r
private def H (r : ℝ) := Q r + (Real.sqrt 2/2)*Q (Real.sqrt 2*r)

private theorem pair_eq {r : ℝ} (hr : 0 < r) :
    H r = (4*P (r^2)-P ((2*r)^2))/(2*r) := by
  have hc : 0 < Real.sqrt 2 := by positivity
  have hc2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold H Q
  rw [mul_pow,hc2,splitDifference_eq _ manuscriptWindow_support (by positivity),
    splitDifference_eq _ manuscriptWindow_support (by positivity)]
  rw [show (2*r)^2 = 2*(2*r^2) by ring]
  dsimp only [P]
  field_simp
  ring

private theorem update {r : ℝ} (hr : 0 < r) : H r = 2*E r - E (2*r) := by
  rw [pair_eq hr]
  unfold E manuscriptPrimeError P
  field_simp
  ring

private theorem err_sublinear : Tendsto (fun r ↦ E r/r) atTop (𝓝 0) := by
  have hq : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := tendsto_pow_atTop_iff.mpr (by decide)
  have hl := (tendsto_manuscript_splitWindow_div.comp hq).sub_const D
  rw [sub_self] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,E,manuscriptPrimeError,D]
  field_simp

private theorem err_recurrent :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n ↦ E (r n)) atTop (𝓝 (-1)) := by
  obtain ⟨u,_,ht,h4,hE⟩ := manuscript_prime_error_subsequence
  refine ⟨fun n ↦ Real.sqrt (u n),Real.tendsto_sqrt_atTop.comp ht,hE.congr (fun n ↦ ?_)⟩
  dsimp only [E]
  rw [Real.sq_sqrt (show 0 ≤ u n by linarith [h4 n])]

/-- A bound on a dyadic difference propagates backwards from the sublinear
boundary condition. Applying this to both signs preserves the endpoints of
any interval containing the differences on a tail. -/
private theorem ladder_upper {e f : ℝ → ℝ} (he : Tendsto (fun r ↦ e r/r) atTop (𝓝 0))
    (hf : ∀ r, 0 < r → f r = 2*e r - e (2*r)) {A C : ℝ} (hA : 0 < A)
    (hC : ∀ r, A ≤ r → f r ≤ C) {r : ℝ} (hr : A ≤ r) : e r ≤ C := by
  have hr0 := hA.trans_le hr
  have ht : Tendsto (fun j : ℕ ↦ (2:ℝ)^j*r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hr0
  have hl := (he.comp ht).sub (ht.const_div_atTop C)
  rw [sub_zero] at hl
  have hind (j : ℕ) : (2:ℝ)^j * (e r-C) ≤ e (2^j*r)-C := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj := le_mul_of_one_le_left hr0.le (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2))
      have h := hC _ (hr.trans hj)
      rw [hf _ (hr0.trans_le hj)] at h
      rw [pow_succ,show (2:ℝ)^j*2*r = 2*(2^j*r) by ring]
      linarith
  have hg : (e r-C)/r ≤ 0 := by
    apply ge_of_tendsto' hl
    intro j
    dsimp only [Function.comp_apply]
    rw [← sub_div]
    apply (div_le_div_iff₀ hr0 (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right (hind j) hr0.le
    linarith only [hh]
  linarith [(div_le_iff₀ hr0).mp hg]

private theorem H_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt H
    (deriv Q r + (Real.sqrt 2/2)*(deriv Q (Real.sqrt 2*r)*Real.sqrt 2)) r := by
  have hq := manuscript_signed_radial_derivative.1
  have hd := ((hq _ (show 0 < Real.sqrt 2*r by positivity)).hasDerivAt.comp r
    ((hasDerivAt_id r).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2/2)
  simpa [H,Function.comp_def] using (hq r hr).hasDerivAt.add hd

private theorem H_derivative_limit : Tendsto (deriv H) atTop (𝓝 0) := by
  have hq : Tendsto (deriv Q) atTop (𝓝 0) := manuscript_signed_radial_derivative.2
  have ht := tendsto_id.const_mul_atTop (show 0 < Real.sqrt 2 by positivity)
  have hl := hq.add (((hq.comp ht).mul_const (Real.sqrt 2)).const_mul (Real.sqrt 2/2))
  simp only [zero_mul,mul_zero,add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (H_deriv hr).deriv.symm

private theorem H_recurrent {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ r ∈ Ici A, |H r-(-1)| < ε := by
  obtain ⟨u,hu,huE⟩ := err_recurrent
  have hlo : ∃ r ∈ Ici A, H r < -1+ε := by
    by_contra! h
    have hl (r : ℝ) (hr : A ≤ r) : -E r ≤ -(-1+ε) := by
      apply ladder_upper (e := fun t ↦ -E t) (f := fun t ↦ -H t) _ _ hA _ hr
      · simpa only [neg_div,neg_zero] using err_sublinear.neg
      · intro t ht
        change -H t = 2*(-E t)-(-E (2*t))
        rw [update ht]
        ring
      · intro t ht
        exact neg_le_neg (h t ht)
    obtain ⟨n,hn,hval⟩ := ((hu.eventually (eventually_ge_atTop A)).and
      (huE.eventually_lt_const (show (-1:ℝ) < -1+ε by linarith))).exists
    linarith [hl _ hn]
  have hhi : ∃ r ∈ Ici A, -1-ε < H r := by
    by_contra! h
    have hl (r : ℝ) (hr : A ≤ r) : E r ≤ -1-ε :=
      ladder_upper err_sublinear (fun _ ht ↦ update ht) hA h hr
    obtain ⟨n,hn,hval⟩ := ((hu.eventually (eventually_ge_atTop A)).and
      (huE.eventually_const_lt (show (-1:ℝ)-ε < -1 by linarith))).exists
    linarith [hl _ hn]
  obtain ⟨r,hr,hl⟩ := hlo
  obtain ⟨s,hs,hh⟩ := hhi
  by_cases hrb : -1-ε < H r
  · exact ⟨r,hr,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  by_cases hsb : H s < -1+ε
  · exact ⟨s,hs,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  have hc : ContinuousOn H (Ici A) := fun t ht ↦ (H_deriv (hA.trans_le ht)).continuousAt.continuousWithinAt
  obtain ⟨w,hw,he⟩ := isPreconnected_Ici.intermediate_value hr hs hc
    (show (-1:ℝ) ∈ Icc (H r) (H s) from ⟨by linarith,by linarith⟩)
  exact ⟨w,hw,by rw [he,sub_self,abs_zero]; exact hε⟩

private theorem H_ceiling_error :
    Tendsto (fun r : ℝ ↦ H ⌈r⌉₊ - H r) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := H_derivative_limit.norm.eventually
    (gt_mem_nhds (show ‖(0:ℝ)‖ < ε/2 by simpa using half_pos hε))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ)] with r hrT hr
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := H) (f' := deriv H) (a := r) (b := (⌈r⌉₊:ℝ)) (C := ε/2)
    (fun w hw ↦ (H_deriv (hr.trans_le hw.1)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun w hw ↦ (hT w (hrT.trans hw.1)).le) (⌈r⌉₊:ℝ) (right_mem_Icc.mpr (Nat.le_ceil _))
  rw [dist_zero_right]
  refine h.trans_lt ?_
  have hh := Nat.ceil_lt_add_one hr.le
  nlinarith [mul_lt_mul_of_pos_left (show (⌈r⌉₊:ℝ)-r < 1 by linarith) (half_pos hε)]

/-- The actual unsigned split-prime counts, paired across two consecutive
integer-square dyadic scales, attain the normalized prime-square bias −1
along a strictly increasing sequence. -/
theorem manuscript_square_pair_recurrent :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ (4*splitWindow manuscriptWindow ((k j:ℝ)^2) -
        splitWindow manuscriptWindow ((2*(k j:ℝ))^2))/(2*(k j:ℝ))) atTop (𝓝 (-1)) := by
  have he (j : ℕ) := H_recurrent (A := (j:ℝ)+1) (ε := 1/((j:ℝ)+1)) (by positivity) (by positivity)
  choose r hr hsmall using he
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono (fun j ↦
    (by linarith [show (j:ℝ)+1 ≤ r j from hr j] : (j:ℝ) ≤ r j)) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun j ↦ H (r j) - (-1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun j ↦ (hsmall j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let k := fun j ↦ ⌈r j⌉₊
  have hk := tendsto_nat_ceil_atTop.comp ht
  have hsum := ((H_ceiling_error.comp ht).add hlim).add_const (-1)
  have hpair : Tendsto (fun j ↦ (4*P ((k j:ℝ)^2) - P ((2*(k j:ℝ))^2))/(2*(k j:ℝ))) atTop (𝓝 (-1)) := by
    simp only [zero_add] at hsum
    apply hsum.congr
    intro j
    have hj : 0 < (k j:ℝ) := (show 0 < r j by linarith [show (j:ℝ)+1 ≤ r j from hr j,Nat.cast_nonneg (α := ℝ) j]).trans_le (Nat.le_ceil _)
    dsimp only [Function.comp_apply]
    rw [← pair_eq hj]
    dsimp only [k]
    ring
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop hk
  exact ⟨k ∘ φ,hm,hk.comp hφ.tendsto_atTop,hpair.comp hφ.tendsto_atTop⟩

/-- Every uniform bound on a tail of the paired ordinary split-prime counts
has constant at least one. -/
theorem manuscript_square_pair_constant_lower {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, |(4*splitWindow manuscriptWindow ((n:ℝ)^2) -
      splitWindow manuscriptWindow ((2*(n:ℝ))^2))/(2*(n:ℝ))| ≤ C) : 1 ≤ C := by
  obtain ⟨k,_,hk,h⟩ := manuscript_square_pair_recurrent
  simpa using le_of_tendsto h.abs (hk.eventually hC)

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_pair_recurrent
#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_pair_constant_lower
