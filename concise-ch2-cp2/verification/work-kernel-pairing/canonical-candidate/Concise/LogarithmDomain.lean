import Concise.RadialLogReadouts

/-! Exact logarithm domains for CDI1220–1233. The compact example diagnoses an
omitted ordinary-log domain guard; it does not refute the non-log modulus law,
and no contradiction is claimed using Lean's totalized Real.log at zero. -/
noncomputable section
namespace Concise.LogarithmDomain
open HermitianCycles

/-- The ordinary real logarithm of the modulus requires this positive argument. -/
theorem overlap_log_domain_iff (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u)
    (hv : AffineStabilizerMoment.Physical compact v) :
    0 < ‖RadialLogReadouts.normalizedOverlap compact u v‖ ↔
      signedDenominator compact u v ≠ 0 := by
  rw [norm_pos_iff, RadialLogReadouts.normalizedOverlap, div_ne_zero_iff]
  have hn : (Real.sqrt ((RadialLogReadouts.rawKernel compact u u).re *
      (RadialLogReadouts.rawKernel compact v v).re) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (RadialLogReadouts.normalizer_valid compact u v hu hv).1)
  rw [and_iff_left hn, RadialLogReadouts.rawKernel_signed]
  cases compact <;> simp

/-- Real representative of the source eta, with its actual scalar denominator. -/
def pairModulus (compact : Bool) (u v : Affine) : ℝ :=
  Complex.normSq (signedDenominator compact u v) /
    (RadialLogReadouts.base compact u * RadialLogReadouts.base compact v)

theorem pairModulus_eq_actual (compact : Bool) (u v : Affine) :
    (pairModulus compact u v : ℂ) = SignedMetricReadout.affineModulus compact u v := by
  simp [pairModulus, SignedMetricReadout.affineModulus,
    AffineStabilizerMoment.signedDenominator_eq_real,
    RadialLogReadouts.base, RadialMoment.energy_eq]

theorem pair_log_domain_iff (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u)
    (hv : AffineStabilizerMoment.Physical compact v) :
    0 < pairModulus compact u v ↔ signedDenominator compact u v ≠ 0 := by
  unfold pairModulus
  rw [div_pos_iff_of_pos_right (mul_pos (RadialLogReadouts.base_positive compact u hu)
    (RadialLogReadouts.base_positive compact v hv))]
  exact Complex.normSq_pos

theorem ordinary_log_domains_iff (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u)
    (hv : AffineStabilizerMoment.Physical compact v) :
    (0 < ‖RadialLogReadouts.normalizedOverlap compact u v‖ ∧
      0 < pairModulus compact u v) ↔ signedDenominator compact u v ≠ 0 := by
  rw [overlap_log_domain_iff compact u v hu hv, pair_log_domain_iff compact u v hu hv,
    and_self]

def left : Affine := ![1, 0]
def right : Affine := ![-1, 0]

theorem left_physical : AffineStabilizerMoment.Physical true left :=
  AffineStabilizerMoment.compact_physical left

theorem right_physical : AffineStabilizerMoment.Physical true right :=
  AffineStabilizerMoment.compact_physical right

theorem compact_pair_values :
    signedDenominator true left right = 0 ∧
    signedDenominator true left left = 2 ∧
    signedDenominator true right right = 2 := by
  norm_num [left, right, signedDenominator, Drk.FPL.KernelJetCarrier.overlap,
    Fin.sum_univ_two]

theorem compact_pair_orthogonal :
    signedHermitian true (affineLift left) (affineLift right) = 0 := by
  rw [affine_pairing]
  exact compact_pair_values.1

theorem compact_kernel_values :
    RadialLogReadouts.rawKernel true left right = 0 ∧
    RadialLogReadouts.rawKernel true left left = 8 ∧
    RadialLogReadouts.rawKernel true right right = 8 := by
  simp only [RadialLogReadouts.rawKernel_signed, ↓reduceIte,
    compact_pair_values.1, compact_pair_values.2.1, compact_pair_values.2.2]
  norm_num

theorem compact_normalizer_value :
    Real.sqrt ((RadialLogReadouts.rawKernel true left left).re *
      (RadialLogReadouts.rawKernel true right right).re) = 8 := by
  rw [compact_kernel_values.2.1, compact_kernel_values.2.2]
  norm_num

theorem compact_points_distinct :
    SignedMetricReadout.compactPoint left ≠ SignedMetricReadout.compactPoint right := by
  intro h
  have h0 := congrFun (SignedMetricReadout.compactPoint_injective h) 0
  norm_num [left, right] at h0

theorem compact_zero_overlap : RadialLogReadouts.normalizedOverlap true left right = 0 := by
  unfold RadialLogReadouts.normalizedOverlap
  rw [compact_kernel_values.1, zero_div]

theorem compact_zero_pair_modulus : SignedMetricReadout.affineModulus true left right = 0 := by
  simp [SignedMetricReadout.affineModulus, compact_pair_values.1]

theorem compact_zero_pair_real : pairModulus true left right = 0 := by
  apply Complex.ofReal_injective
  simpa using (pairModulus_eq_actual true left right).trans compact_zero_pair_modulus

/-- A legal physical compact pair lies outside both ordinary-log domains. -/
theorem compact_missing_log_guard :
    AffineStabilizerMoment.Physical true left ∧
    AffineStabilizerMoment.Physical true right ∧
    RadialLogReadouts.normalizedOverlap true left right = 0 ∧
    SignedMetricReadout.affineModulus true left right = 0 ∧
    ¬ (0 < ‖RadialLogReadouts.normalizedOverlap true left right‖ ∧
      0 < pairModulus true left right) := by
  refine ⟨left_physical, right_physical, compact_zero_overlap, compact_zero_pair_modulus, ?_⟩
  simp [compact_zero_overlap]

/-- On the exact hyperbolic ball, the geometric cosh readout makes the guard automatic. -/
theorem noncompact_denominator_nonzero (u v : SignedMetricReadout.Ball) :
    signedDenominator false u.val v.val ≠ 0 := by
  intro hz
  have hm : SignedMetricReadout.affineModulus false u.val v.val = 0 := by
    simp [SignedMetricReadout.affineModulus, hz]
  have hc : ((Real.cosh (SignedMetricReadout.noncompactDistance u v / 2) ^ 2 : ℝ) : ℂ) = 0 :=
    (SignedMetricReadout.noncompact_metric_readout u v).trans hm
  have h : Real.cosh (SignedMetricReadout.noncompactDistance u v / 2) ^ 2 = 0 :=
    Complex.ofReal_injective hc
  have hp := Real.cosh_pos (SignedMetricReadout.noncompactDistance u v / 2)
  nlinarith

theorem noncompact_log_domains (u v : SignedMetricReadout.Ball) :
    0 < ‖RadialLogReadouts.normalizedOverlap false u.val v.val‖ ∧
    0 < pairModulus false u.val v.val :=
  (ordinary_log_domains_iff false u.val v.val
    (RadialLogReadouts.ball_physical u) (RadialLogReadouts.ball_physical v)).2
    (noncompact_denominator_nonzero u v)

end Concise.LogarithmDomain
