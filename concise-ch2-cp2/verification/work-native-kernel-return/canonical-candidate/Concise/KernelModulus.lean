import Concise.LogarithmDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The non-log source formula includes compact orthogonal pairs. The ordinary
logarithmic formula below retains the exact proved nonzero off-diagonal guard. -/
noncomputable section
namespace Concise.KernelModulus
open HermitianCycles

theorem overlap_norm_sq (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u)
    (hv : AffineStabilizerMoment.Physical compact v) :
    ‖RadialLogReadouts.normalizedOverlap compact u v‖ ^ 2 =
      if compact then LogarithmDomain.pairModulus compact u v ^ 3
      else (LogarithmDomain.pairModulus compact u v ^ 3)⁻¹ := by
  unfold RadialLogReadouts.normalizedOverlap
  rw [norm_div, div_pow]
  have hs : ‖((Real.sqrt ((RadialLogReadouts.rawKernel compact u u).re *
      (RadialLogReadouts.rawKernel compact v v).re) : ℝ) : ℂ)‖ ^ 2 =
      RadialLogReadouts.diagonalKernel compact u * RadialLogReadouts.diagonalKernel compact v := by
    rw [RadialLogReadouts.rawKernel_diagonal, RadialLogReadouts.rawKernel_diagonal]
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (mul_pos (RadialLogReadouts.diagonal_positive compact u hu)
      (RadialLogReadouts.diagonal_positive compact v hv)).le
  rw [hs, RadialLogReadouts.rawKernel_signed]
  cases compact with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, norm_inv, norm_pow,
      RadialLogReadouts.diagonalKernel, LogarithmDomain.pairModulus,
      Complex.normSq_eq_norm_sq]
    simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_pow]
    ring_nf
    simp only [inv_inv]
  | true =>
    simp only [↓reduceIte, norm_pow, RadialLogReadouts.diagonalKernel,
      LogarithmDomain.pairModulus, Complex.normSq_eq_norm_sq, div_pow, mul_pow]
    ring

theorem pairModulus_nonneg (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u)
    (hv : AffineStabilizerMoment.Physical compact v) :
    0 ≤ LogarithmDomain.pairModulus compact u v :=
  div_nonneg (Complex.normSq_nonneg _) (mul_pos
    (RadialLogReadouts.base_positive compact u hu)
    (RadialLogReadouts.base_positive compact v hv)).le

theorem overlap_modulus (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u)
    (hv : AffineStabilizerMoment.Physical compact v) :
    ‖RadialLogReadouts.normalizedOverlap compact u v‖ =
      LogarithmDomain.pairModulus compact u v ^ (if compact then (3/2 : ℝ) else -(3/2 : ℝ)) := by
  have he := pairModulus_nonneg compact u v hu hv
  have hp := Real.rpow_nonneg he (if compact then (3/2 : ℝ) else -(3/2 : ℝ))
  have hs := overlap_norm_sq compact u v hu hv
  have hr : (LogarithmDomain.pairModulus compact u v ^
      (if compact then (3/2 : ℝ) else -(3/2 : ℝ))) ^ 2 =
      if compact then LogarithmDomain.pairModulus compact u v ^ 3
      else (LogarithmDomain.pairModulus compact u v ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul he]
    cases compact <;> norm_num [Real.rpow_neg, Real.rpow_natCast]; rfl
  nlinarith [norm_nonneg (RadialLogReadouts.normalizedOverlap compact u v)]

theorem guarded_logarithm (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u)
    (hv : AffineStabilizerMoment.Physical compact v)
    (hB : signedDenominator compact u v ≠ 0) :
    -Real.log ‖RadialLogReadouts.normalizedOverlap compact u v‖ =
      -(3 * AffineStabilizerMoment.realSign compact / 2) *
        Real.log (LogarithmDomain.pairModulus compact u v) := by
  have he := (LogarithmDomain.pair_log_domain_iff compact u v hu hv).2 hB
  rw [overlap_modulus compact u v hu hv, Real.log_rpow he]
  cases compact <;> simp [AffineStabilizerMoment.realSign]; ring

/-- Both source modulus formulas, including zero compact overlap. -/
theorem source_modulus_pair :
    (∀ u v : Affine, ‖RadialLogReadouts.normalizedOverlap true u v‖ =
      LogarithmDomain.pairModulus true u v ^ (3/2 : ℝ)) ∧
    (∀ u v : SignedMetricReadout.Ball,
      ‖RadialLogReadouts.normalizedOverlap false u.val v.val‖ =
        LogarithmDomain.pairModulus false u.val v.val ^ (-(3/2 : ℝ))) := by
  constructor
  · intro u v
    simpa using overlap_modulus true u v
      (AffineStabilizerMoment.compact_physical u) (AffineStabilizerMoment.compact_physical v)
  · intro u v
    simpa using overlap_modulus false u.val v.val
      (RadialLogReadouts.ball_physical u) (RadialLogReadouts.ball_physical v)

/-- Ordinary logarithms retain B_plus!=0; the ball supplies its own B_minus guard. -/
theorem source_guarded_log_pair :
    (∀ u v : Affine, signedDenominator true u v ≠ 0 →
      -Real.log ‖RadialLogReadouts.normalizedOverlap true u v‖ =
        -(3/2 : ℝ) * Real.log (LogarithmDomain.pairModulus true u v)) ∧
    (∀ u v : SignedMetricReadout.Ball,
      -Real.log ‖RadialLogReadouts.normalizedOverlap false u.val v.val‖ =
        (3/2 : ℝ) * Real.log (LogarithmDomain.pairModulus false u.val v.val)) := by
  constructor
  · intro u v hB
    simpa [AffineStabilizerMoment.realSign] using guarded_logarithm true u v
      (AffineStabilizerMoment.compact_physical u) (AffineStabilizerMoment.compact_physical v) hB
  · intro u v
    have h := guarded_logarithm false u.val v.val
      (RadialLogReadouts.ball_physical u) (RadialLogReadouts.ball_physical v)
      (LogarithmDomain.noncompact_denominator_nonzero u v)
    norm_num [AffineStabilizerMoment.realSign] at h
    linarith

end Concise.KernelModulus
