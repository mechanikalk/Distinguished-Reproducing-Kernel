import ManuscriptCompactTailRate

noncomputable section
open CompactDualHeight Filter MeasureTheory
open scoped Topology
namespace CompactDualSpectrum.FloorIteration

/-- Two successive compact values with the relative weight prescribed by
the reconstruction. Doubling the radius takes the physical square to
`(2 n)²`. -/
def manuscriptCompactSquarePair (n : ℕ) : ℂ :=
  manuscriptCompactPrimeSum ((n:ℝ)^2) +
    (((Real.sqrt 2)⁻¹ : ℝ):ℂ) * manuscriptCompactPrimeSum (2*(n:ℝ)^2)

/-- After two steps, both endpoints of the exact compact reconstruction are
integer squares. -/
theorem manuscriptCompactReconstruction_square_step {n : ℕ} (hn : 0 < n) :
    manuscriptCompactReconstruction ((n:ℝ)^2) =
      (manuscriptCompactSquarePair n + manuscriptCompactReconstruction ((2*(n:ℝ))^2))/2 := by
  have hx : 0 < (n:ℝ)^2 := by positivity
  rw [manuscriptCompactReconstruction_step hx,
    manuscriptCompactReconstruction_step (x := 2*(n:ℝ)^2) (by positivity),
    show 2*(2*(n:ℝ)^2) = (2*(n:ℝ))^2 by ring]
  have hq : ((((Real.sqrt 2)⁻¹ : ℝ):ℂ))^2 = 1/2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_inv]
    norm_num
  unfold manuscriptCompactSquarePair
  linear_combination manuscriptCompactReconstruction ((2*(n:ℝ))^2) * hq

/-- The two completed arithmetic cutoffs cancel the intermediate prime
window at scale `2n²`. The two surviving windows have square scales. -/
theorem manuscript_signed_square_pair {n : ℕ} (hn : 0 < n) :
    (2*splitDifference manuscriptWindow ((n:ℝ)^2) +
        splitDifference manuscriptWindow (2*(n:ℝ)^2))/(2*(n:ℝ)) =
      (4*splitWindow manuscriptWindow ((n:ℝ)^2) -
        splitWindow manuscriptWindow ((2*(n:ℝ))^2))/(2*(n:ℝ)) := by
  rw [splitDifference_eq _ manuscriptWindow_support (by positivity : 0<(n:ℝ)^2),
    splitDifference_eq _ manuscriptWindow_support (by positivity : 0<2*(n:ℝ)^2),
    show 2*(2*(n:ℝ)^2) = (2*(n:ℝ))^2 by ring]
  ring

/-- At radius `n` the two surviving prime windows sample disjoint annuli.
For the rescaled prime variable `t = p/n²`, the first window ends at two
and the second starts strictly above two. -/
theorem manuscript_square_pair_abs_weight (t : ℝ) :
    |4 * manuscriptWindow t - manuscriptWindow (t/4)| =
      4 * manuscriptWindow t + manuscriptWindow (t/4) := by
  by_cases ht : t ≤ 2
  · have h₀ : manuscriptWindow (t/4) = 0 := by
      by_contra h
      have hl := (manuscriptWindow_support h).1
      linarith
    rw [h₀, sub_zero, add_zero, abs_of_nonneg (mul_nonneg (by norm_num) (manuscriptWindow_nonneg _))]
  · have h₀ : manuscriptWindow t = 0 := by
      by_contra h
      exact ht (manuscriptWindow_support h).2
    rw [h₀, mul_zero, zero_sub, abs_neg, zero_add, abs_of_nonneg (manuscriptWindow_nonneg _)]

/-- Taking absolute values before summing over the common completed cutoff
gives the sum, with positive signs, of the two prime windows. -/
theorem manuscript_square_pair_unsigned_mass {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ PrimeTorus.splitPrimes ⌊8*(n:ℝ)^2⌋₊, 2*Real.log p *
      |4*manuscriptWindow ((p:ℝ)/(n:ℝ)^2) - manuscriptWindow ((p:ℝ)/(2*(n:ℝ))^2)|) =
      4*splitWindow manuscriptWindow ((n:ℝ)^2) + splitWindow manuscriptWindow ((2*(n:ℝ))^2) := by
  have hx : 0 < (n:ℝ)^2 := by positivity
  rw [splitWindow_eq_of_cutoff _ manuscriptWindow_support hx (T := 8*(n:ℝ)^2) (by linarith),
    splitWindow_eq_of_cutoff _ manuscriptWindow_support (by positivity : 0 < (2*(n:ℝ))^2)
      (T := 8*(n:ℝ)^2) (by ring_nf; rfl)]
  unfold PrimeTorus.primeSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [show (p:ℝ)/(2*(n:ℝ))^2 = ((p:ℝ)/(n:ℝ)^2)/4 by ring, manuscript_square_pair_abs_weight]
  ring

/-- The squared-radius scaling of that unsigned mass has limit four times
the density of the manuscript window. In units of the signed target it
therefore grows linearly with the radius. -/
theorem tendsto_manuscript_square_pair_unsigned_mass :
    Tendsto (fun n : ℕ ↦ (4*splitWindow manuscriptWindow ((n:ℝ)^2) +
      splitWindow manuscriptWindow ((2*(n:ℝ))^2))/(2*(n:ℝ)^2)) atTop
      (𝓝 (4 * ∫ t in Set.Ioi (0:ℝ), manuscriptWindow t)) := by
  let D := ∫ t in Set.Ioi (0:ℝ), manuscriptWindow t
  have hpow : Tendsto (fun t : ℝ ↦ t^2) atTop atTop := (tendsto_pow_atTop_iff).mpr (by decide)
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := tendsto_manuscript_splitWindow_div.comp (hpow.comp hn)
  have h₂ := tendsto_manuscript_splitWindow_div.comp (hpow.comp (hn.const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have h := (h₁.add h₂).const_mul 2
  rw [show 2*(D+D) = 4*D by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  dsimp only [Function.comp_apply]
  field_simp [hp]
  ring

/-- The complete finite compact pair reproduces the two square-window
counts with error below `3/(8192 n)` at each positive integer radius. -/
theorem manuscriptCompactSquarePair_error {n : ℕ} (hn : 0 < n) :
    ‖manuscriptCompactSquarePair n -
      (((4*splitWindow manuscriptWindow ((n:ℝ)^2) -
         splitWindow manuscriptWindow ((2*(n:ℝ))^2))/(2*(n:ℝ)) : ℝ):ℂ)‖ <
        3/(8192*(n:ℝ)) := by
  rw [← manuscript_signed_square_pair hn]
  let x := (n:ℝ)^2
  let F := manuscriptCompactPrimeSum
  let S := splitDifference manuscriptWindow
  let A : ℂ := (n:ℂ)*F x - (S x:ℂ)
  let B : ℂ := ((Real.sqrt 2:ℂ)*(n:ℂ))*F (2*x) - (S (2*x):ℂ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : Real.sqrt x = (n:ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have hA : ‖A‖ < 1/4096 := by
    have h := (le_max_left ..).trans_lt (manuscriptCompact_both_errors_lt hx)
    rwa [norm_sub_rev, hr, Complex.ofReal_natCast] at h
  have hB : ‖B‖ < 1/4096 := by
    have h := (le_max_left ..).trans_lt (manuscriptCompact_both_errors_lt (x := 2*x) (by positivity))
    rwa [norm_sub_rev, Real.sqrt_mul (by norm_num : (0:ℝ)≤2), hr, Complex.ofReal_mul,
      Complex.ofReal_natCast] at h
  have id : (2*(n:ℂ)) * (manuscriptCompactSquarePair n -
      (((2*S x + S (2*x))/(2*(n:ℝ)):ℝ):ℂ)) = 2*A + B := by
    have hrt : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hnr : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hrr : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
    dsimp only [manuscriptCompactSquarePair,A,B,F]
    change 2*(n:ℂ)*(manuscriptCompactPrimeSum x + _ * manuscriptCompactPrimeSum (2*x) - _) = _
    push_cast
    field_simp [hnr,hrr]
    linear_combination -(n:ℂ)*manuscriptCompactPrimeSum (2*x)*hrt
  have hbound : ‖2*A+B‖ < 3/4096 := by
    apply (norm_add_le ..).trans_lt
    rw [norm_mul, Complex.norm_two]
    linarith
  rw [← id,norm_mul,norm_mul,Complex.norm_two,Complex.norm_natCast] at hbound
  apply (lt_div_iff₀ (by positivity : 0 < 8192*(n:ℝ))).mpr
  change ‖manuscriptCompactSquarePair n - (((2*S x+S (2*x))/(2*(n:ℝ)):ℝ):ℂ)‖ * (8192*(n:ℝ)) < 3
  linarith

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactReconstruction_square_step
#print axioms CompactDualSpectrum.FloorIteration.manuscript_signed_square_pair
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactSquarePair_error

#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_pair_abs_weight

#print axioms CompactDualSpectrum.FloorIteration.manuscript_square_pair_unsigned_mass
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscript_square_pair_unsigned_mass
