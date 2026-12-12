import ManuscriptCompactCutoff
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open Finset Filter Set MeasureTheory
open scoped Topology

namespace CompactDualSpectrum.FloorIteration
open CompactDualHeight

private abbrev q : ℝ := (Real.sqrt 2)⁻¹

private theorem q_nonneg : 0 ≤ q := by dsimp [q]; positivity
private theorem q_lt_one : q < 1 := by
  exact inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two

/-- Partial sums on the compact-frequency dyadic ladder, using the canonical finite
band at every physical scale. -/
def manuscriptCompactReconstructionPartial (x : ℝ) (m : ℕ) : ℂ :=
  ∑ j ∈ range m, (((Real.sqrt 2)⁻¹ ^ j / 2 : ℝ) : ℂ) * manuscriptCompactPrimeSum (2^j*x)

/-- Reconstruction from the ordinary sequence of partial sums of finite Fourier
sums on the compact orbit. -/
def manuscriptCompactReconstruction (x : ℝ) : ℂ :=
  limUnder atTop (manuscriptCompactReconstructionPartial x)

private abbrev centeredValue (x : ℝ) : ℂ :=
  (((splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y) * x) /
    Real.sqrt x : ℝ) : ℂ)

private abbrev signedValue (x : ℝ) : ℂ := ((splitDifference manuscriptWindow x / Real.sqrt x : ℝ) : ℂ)

private def weightedError (x : ℝ) (j : ℕ) : ℂ :=
  ((q^j/2 : ℝ) : ℂ) * (manuscriptCompactPrimeSum (2^j*x) - signedValue (2^j*x))

private theorem error_bound {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ‖weightedError x j‖ ≤ 125 * q^j := by
  have hp : 0 < (2:ℝ)^j*x := by positivity
  have hw : 0 ≤ q^j/2 := div_nonneg (pow_nonneg q_nonneg _) (by norm_num)
  rw [weightedError,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left ((manuscriptCompactPrimeSum_error hp).trans manuscriptOrbitTailConstant_lt.le) hw).trans_eq ?_
  ring

private theorem geometric_bound : HasSum (fun j : ℕ ↦ 125 * q^j) (250 / (2-Real.sqrt 2)) := by
  have h := (hasSum_geometric_of_lt_one q_nonneg q_lt_one).mul_left (125:ℝ)
  convert h using 1
  have hqv : q = Real.sqrt 2 / 2 := by
    dsimp [q]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hqv,show 1 - Real.sqrt 2 / 2 = (2-Real.sqrt 2)/2 by ring,inv_div]
  ring

private theorem sqrt_dyad (j : ℕ) : Real.sqrt ((2:ℝ)^j) = (Real.sqrt 2)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]

private theorem arithmetic_summand {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ((q^j/2 : ℝ) : ℂ) * signedValue (2^j*x) =
      (((Real.sqrt x / 2) * (splitDifference manuscriptWindow (2^j*x) / (2^j*x)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  let t := (2:ℝ)^j*x
  have ht : 0 < t := by dsimp [t]; positivity
  have hq : q^j * Real.sqrt t = Real.sqrt x := by
    dsimp only [q,t]
    rw [Real.sqrt_mul (by positivity),sqrt_dyad,inv_pow,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  change q^j/2 * (splitDifference manuscriptWindow t / Real.sqrt t) =
    Real.sqrt x/2 * (splitDifference manuscriptWindow t / t)
  rw [←hq]
  field_simp [(Real.sqrt_pos.mpr ht).ne',ht.ne']
  nlinarith [Real.sq_sqrt ht.le,
    congrArg (fun u : ℝ ↦ splitDifference manuscriptWindow t * u) (Real.sq_sqrt ht.le)]

private theorem arithmetic_partial_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ range m, ((q^j/2 : ℝ) : ℂ) * signedValue (2^j*x))
      atTop (𝓝 (centeredValue x)) := by
  have h := (manuscript_dyadic_series_limit hx).const_mul (Real.sqrt x / 2)
  have he := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  convert he using 1
  · ext m
    simp only [arithmetic_summand hx,Function.comp_apply,Finset.mul_sum,Complex.ofReal_sum]
  · congr 2
    apply congrArg Complex.ofReal
    change (splitWindow manuscriptWindow x - _ * x) / Real.sqrt x =
      (Real.sqrt x / 2) * (2 * (splitWindow manuscriptWindow x / x - _))
    field_simp [hx.ne',(Real.sqrt_pos.mpr hx).ne']
    nlinarith [Real.sq_sqrt hx.le,
      congrArg (fun t : ℝ ↦ splitWindow manuscriptWindow x * t) (Real.sq_sqrt hx.le),
      congrArg (fun t : ℝ ↦ (∫ y in Set.Ioi 0, manuscriptWindow y) * x * t) (Real.sq_sqrt hx.le)]

private theorem reconstructed_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (manuscriptCompactReconstructionPartial x) atTop
      (𝓝 (centeredValue x + ∑' j, weightedError x j)) := by
  have herr := geometric_bound.summable.of_norm_bounded (error_bound hx)
  apply ((arithmetic_partial_limit hx).add herr.hasSum.tendsto_sum_nat).congr
  intro m
  dsimp only [manuscriptCompactReconstructionPartial]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [weightedError]
  ring

/-- For every positive physical scale the ordinary partial sums of the
weighted finite compact spectra converge to the reconstructed response. -/
theorem tendsto_manuscriptCompactReconstructionPartial {x : ℝ} (hx : 0 < x) :
    Tendsto (manuscriptCompactReconstructionPartial x) atTop (𝓝 (manuscriptCompactReconstruction x)) := by
  rw [manuscriptCompactReconstruction, (reconstructed_limit hx).limUnder_eq]
  exact reconstructed_limit hx

private theorem reconstruction_error_eq {x : ℝ} (hx : 0 < x) :
    manuscriptCompactReconstruction x - centeredValue x = ∑' j, weightedError x j := by
  rw [manuscriptCompactReconstruction,(reconstructed_limit hx).limUnder_eq,add_sub_cancel_left]

/-- The discrepancy of the reconstructed response is the geometric sum of
the signed truncation errors on its dyadic scales. -/
theorem manuscriptCompactReconstruction_error_series {x : ℝ} (hx : 0 < x) :
    manuscriptCompactReconstruction x -
        (((splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x) /
          Real.sqrt x : ℝ) : ℂ) =
      ∑' j : ℕ, (((Real.sqrt 2)⁻¹ ^ j / 2 : ℝ) : ℂ) *
        (manuscriptCompactPrimeSum (2^j*x) -
          ((splitDifference manuscriptWindow (2^j*x) / Real.sqrt (2^j*x) : ℝ) : ℂ)) :=
  reconstruction_error_eq hx

/-- Uniform error for the response reconstructed entirely from finite compact
Fourier sums, compared with the centered and normalized ordinary split count. -/
theorem manuscriptCompactReconstruction_error {x : ℝ} (hx : 0 < x) :
    ‖manuscriptCompactReconstruction x -
      (((splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x) /
        Real.sqrt x : ℝ) : ℂ)‖ ≤ 250 / (2-Real.sqrt 2) := by
  rw [reconstruction_error_eq hx]
  exact tsum_of_norm_bounded geometric_bound (error_bound hx)

/-- The error of the compact reconstruction tends to zero over all growing real
scales, after the square-root normalization. -/
theorem tendsto_manuscriptCompactReconstruction_sub_normalized :
    Tendsto (fun x : ℝ ↦ manuscriptCompactReconstruction x -
      (((splitWindow manuscriptWindow x - (∫ y in Set.Ioi 0, manuscriptWindow y)*x) /
        Real.sqrt x : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h₁ (j : ℕ) : Tendsto (fun x : ℝ ↦ weightedError x j) atTop (𝓝 (0:ℂ)) := by
    have h := tendsto_manuscriptCompactPrimeSum_sub_normalized.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < (2:ℝ)^j))
    simpa [weightedError,Function.comp_def] using h.const_mul ((q ^ j / 2 : ℝ):ℂ)
  have h₂ : ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, ‖weightedError x j‖ ≤ 125*q^j :=
    (eventually_gt_atTop (0:ℝ)).mono (fun _ hx ↦ error_bound hx)
  have hsum := tendsto_tsum_of_dominated_convergence geometric_bound.summable h₁ h₂
  have he : (fun x : ℝ ↦ ∑' j, weightedError x j) =ᶠ[atTop]
      (fun x : ℝ ↦ manuscriptCompactReconstruction x - centeredValue x) :=
    (eventually_gt_atTop (0:ℝ)).mono (fun _ hx ↦ (reconstruction_error_eq hx).symm)
  simpa using hsum.congr' he

/-- Bounding the reconstructed compact response uniformly on all real scales
from four onwards is equivalent to the centered prime-count discrepancy estimate. -/
theorem manuscriptCompactReconstruction_bounded_iff :
    (∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → ‖manuscriptCompactReconstruction x‖ ≤ C) ↔
      ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      |splitWindow manuscriptWindow x-(∫ y in Set.Ioi 0, manuscriptWindow y)*x| ≤ C*Real.sqrt x := by
  let B := 250 / (2-Real.sqrt 2)
  have hn {x : ℝ} (hx : 0 < x) :
      ‖centeredValue x‖ =
        |splitWindow manuscriptWindow x-(∫ y in Set.Ioi 0, manuscriptWindow y)*x| / Real.sqrt x := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (Real.sqrt_pos.mpr hx)]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+B,fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp
    rw [←hn hx0]
    apply (norm_le_norm_sub_add (centeredValue x) (manuscriptCompactReconstruction x)).trans
    rw [norm_sub_rev]
    linarith [manuscriptCompactReconstruction_error hx0,hC x hx]
  · rintro ⟨C,hC⟩
    refine ⟨C+B,fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    apply (norm_le_norm_sub_add (manuscriptCompactReconstruction x) (centeredValue x)).trans
    rw [hn hx0]
    linarith [manuscriptCompactReconstruction_error hx0,
      (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mpr (hC x hx)]

/-- The compact reconstruction at one scale consists of its first finite cutoff and
the reconstructed response one dyadic step later. -/
theorem manuscriptCompactReconstruction_step {x : ℝ} (hx : 0 < x) :
    manuscriptCompactReconstruction x = manuscriptCompactPrimeSum x / 2 +
      ((Real.sqrt 2)⁻¹ : ℝ) * manuscriptCompactReconstruction (2*x) := by
  have hstep (m : ℕ) : manuscriptCompactReconstructionPartial x (m+1) =
      manuscriptCompactPrimeSum x / 2 + ((q : ℝ) : ℂ) * manuscriptCompactReconstructionPartial (2*x) m := by
    unfold manuscriptCompactReconstructionPartial
    rw [Finset.sum_range_succ', Finset.mul_sum,add_comm]
    apply congrArg₂ (· + ·)
    · norm_num
      ring
    · apply sum_congr rfl
      intro j _
      rw [pow_succ, pow_succ, mul_assoc]
      push_cast
      ring
  have ht : Tendsto (fun m : ℕ ↦ m+1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_succ m) tendsto_id
  apply tendsto_nhds_unique ((tendsto_manuscriptCompactReconstructionPartial hx).comp ht)
  refine (tendsto_const_nhds.add
    ((tendsto_manuscriptCompactReconstructionPartial (by positivity : 0 < 2*x)).const_mul
      ((q : ℝ) : ℂ))).congr fun m ↦ ?_
  exact (hstep m).symm

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactReconstructionPartial
#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactReconstruction_error
#print axioms CompactDualSpectrum.FloorIteration.tendsto_manuscriptCompactReconstruction_sub_normalized

#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactReconstruction_bounded_iff

#print axioms CompactDualSpectrum.FloorIteration.manuscriptCompactReconstruction_step
