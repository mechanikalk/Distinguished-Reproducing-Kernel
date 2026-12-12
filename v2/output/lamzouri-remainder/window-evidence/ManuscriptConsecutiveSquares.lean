import ManuscriptCompactRecurrent

noncomputable section
open Filter Set CompactDualHeight
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

/-- Even across the gaps between recurrent blocks, the increment from one
integer square to the next tends to zero along the entire sequence. -/
theorem tendsto_manuscript_compact_adjacent_square_increment :
    Tendsto (fun n : ℕ ↦ manuscriptCompactPrimeSum (((n+1:ℕ):ℝ)^2) -
      manuscriptCompactPrimeSum ((n:ℝ)^2)) atTop (𝓝 0) := by
  let f := fun r : ℝ ↦ splitDifference manuscriptWindow (r^2)/r
  have hd := manuscript_signed_radial_derivative
  have hincr : Tendsto (fun n : ℕ ↦ f ((n:ℝ)+1)-f n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := hd.2.norm.eventually
      (gt_mem_nhds (show ‖(0:ℝ)‖ < ε/2 by simpa using half_pos hε))
    obtain ⟨T,hT⟩ := eventually_atTop.mp he
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop T,eventually_gt_atTop 0] with n hn hn'
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := f) (f' := deriv f) (a := (n:ℝ)) (b := (n:ℝ)+1) (C := ε/2)
      (fun w hw ↦ (hd.1 w (hp.trans_le hw.1)).hasDerivAt.hasDerivWithinAt)
      (fun w hw ↦ (hT w (hn.trans hw.1)).le) ((n:ℝ)+1) (right_mem_Icc.mpr (by linarith))
    rw [dist_zero_right]
    linarith
  have hs : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := tendsto_pow_atTop_iff.mpr (by decide)
  have herr : Tendsto (fun n : ℕ ↦ manuscriptCompactPrimeSum ((n:ℝ)^2) - (f n:ℂ)) atTop (𝓝 0) := by
    apply (tendsto_manuscriptCompactPrimeSum_sub_normalized.comp (hs.comp tendsto_natCast_atTop_atTop)).congr
    intro n
    simp only [Function.comp_apply, Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) n), f]
  have hi := (Complex.continuous_ofReal.tendsto 0).comp hincr
  have hh := ((herr.comp (tendsto_add_atTop_nat 1)).add hi).sub herr
  simp only [Complex.ofReal_zero,zero_add,sub_zero] at hh
  apply hh.congr
  intro n
  simp only [Function.comp_apply,Complex.ofReal_sub,Nat.cast_add,Nat.cast_one]
  ring

/-- Arbitrarily far out, consecutive integer squares of any prescribed length all
recover the prime-square bias to any fixed tolerance. -/
theorem manuscript_compact_consecutive_squares (m N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, N ≤ k ∧ ∀ j : ℕ, j ≤ m →
      ‖manuscriptCompactPrimeSum (((k+j:ℕ):ℝ)^2) - ((Real.sqrt 2 - 2 : ℝ):ℂ)‖ < ε := by
  obtain ⟨u,_,hu,h4,hw⟩ := manuscript_compact_recurrent_intervals
  let B : ℝ := (m:ℝ)+1
  have hB : 0 < B := by dsimp [B]; positivity
  have ht := Real.tendsto_sqrt_atTop.comp hu
  have hgood := ((ht.eventually_ge_atTop (max B (N:ℝ))).and
    (hw (3*B) (by positivity) ε hε)).exists
  obtain ⟨i,hi,hiw⟩ := hgood
  let r := Real.sqrt (u i)
  let k := ⌈r⌉₊
  have hx : 0 ≤ u i := by linarith [h4 i]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r^2 = u i := Real.sq_sqrt hx
  have hrB : B ≤ r := (le_max_left ..).trans hi
  have hN : (N:ℝ) ≤ r := (le_max_right ..).trans hi
  have hk : r ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : (k:ℝ) < r+1 := Nat.ceil_lt_add_one hr
  refine ⟨k, by exact_mod_cast hN.trans hk, fun j hj ↦ ?_⟩
  apply (hiw _ ?_).2
  push_cast
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  have hlow : r ≤ (k:ℝ)+j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hhigh : (k:ℝ)+j ≤ r+B := by dsimp [B]; linarith
  constructor
  · exact hsq ▸ pow_le_pow_left₀ hr hlow 2
  · have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+j) hhigh 2
    change ((k:ℝ)+j)^2 ≤ u i+3*B*r
    nlinarith [mul_le_mul_of_nonneg_left hrB hB.le]

/-- One absolute constant works on arbitrarily long consecutive blocks, with
their initial index arbitrarily large. -/
theorem manuscript_compact_lt_one_on_blocks (m N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∀ j : ℕ, j ≤ m →
      ‖manuscriptCompactPrimeSum (((k+j:ℕ):ℝ)^2)‖ < 1 := by
  obtain ⟨k,hk,h⟩ := manuscript_compact_consecutive_squares m N (by norm_num : (0:ℝ)<1/4)
  refine ⟨k,hk,fun j hj ↦ ?_⟩
  have h₁ : Real.sqrt 2 - 2 ≤ 0 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h₂ : 5/4 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hh := norm_le_norm_sub_add (manuscriptCompactPrimeSum (((k+j:ℕ):ℝ)^2)) (((Real.sqrt 2-2:ℝ):ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos h₁] at hh
  linarith [h j hj]

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_consecutive_squares
#print axioms CompactDualSpectrum.FloorIteration.manuscript_compact_lt_one_on_blocks

#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscript_compact_adjacent_square_increment
