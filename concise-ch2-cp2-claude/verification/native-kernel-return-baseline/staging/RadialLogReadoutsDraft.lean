import Concise.RadialMoment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! CDI1255–1268 and1280–1299, from the actual cubic/inverse-cubic chart kernel.
The compact radius is the source's doubled radial convention. Normalization
uses the positive real diagonal square root, proved legitimate on the physical
faces. No normalized modulus or logarithmic formula is assumed. -/
noncomputable section
namespace Concise.RadialLogReadoutsDraft
open HermitianCycles

def rawKernel (compact : Bool) (u v : Affine) : ℂ := Drk.FPL.KernelJetCarrier.kernel compact 3 u v

def base (compact : Bool) (u : Affine) : ℝ := 1 + AffineStabilizerMoment.realSign compact * RadialMoment.rho u ^ 2

def diagonalKernel (compact : Bool) (u : Affine) : ℝ :=
  if compact then base compact u ^ 3 else (base compact u ^ 3)⁻¹

/-- Literal normalized kernel: the square root is of its actual real diagonals. -/
def normalizedOverlap (compact : Bool) (u v : Affine) : ℂ :=
  rawKernel compact u v /
    (Real.sqrt ((rawKernel compact u u).re * (rawKernel compact v v).re) : ℂ)

theorem rawKernel_signed (compact : Bool) (u v : Affine) :
    rawKernel compact u v = if compact then signedDenominator compact u v ^ 3
      else (signedDenominator compact u v ^ 3)⁻¹ := by
  cases compact <;> simp [rawKernel, Drk.FPL.KernelJetCarrier.kernel, signedDenominator, sub_eq_add_neg]

theorem rawKernel_diagonal (compact : Bool) (u : Affine) :
    rawKernel compact u u = (diagonalKernel compact u : ℂ) := by
  rw [rawKernel_signed, AffineStabilizerMoment.signedDenominator_eq_real, RadialMoment.energy_eq]
  cases compact <;> simp [diagonalKernel, base]

theorem base_positive (compact : Bool) (u : Affine) (hu : AffineStabilizerMoment.Physical compact u) :
    0 < base compact u := by
  simpa [base, AffineStabilizerMoment.Physical, RadialMoment.energy_eq] using hu

theorem diagonal_positive (compact : Bool) (u : Affine) (hu : AffineStabilizerMoment.Physical compact u) :
    0 < diagonalKernel compact u := by
  have hb := base_positive compact u hu
  cases compact with
  | false => change 0 < (base false u ^ 3)⁻¹; positivity
  | true => change 0 < base true u ^ 3; positivity

/-- The source square root is genuinely positive real and squares to the
actual product of complex kernel diagonals; no modulus replacement is assumed. -/
theorem normalizer_valid (compact : Bool) (u v : Affine)
    (hu : AffineStabilizerMoment.Physical compact u) (hv : AffineStabilizerMoment.Physical compact v) :
    0 < Real.sqrt ((rawKernel compact u u).re * (rawKernel compact v v).re) ∧
    ((Real.sqrt ((rawKernel compact u u).re * (rawKernel compact v v).re) : ℂ) ^ 2 =
      rawKernel compact u u * rawKernel compact v v) := by
  rw [rawKernel_diagonal, rawKernel_diagonal]
  simp only [Complex.ofReal_re]
  have hp := mul_pos (diagonal_positive compact u hu) (diagonal_positive compact v hv)
  refine ⟨Real.sqrt_pos.2 hp, ?_⟩
  exact_mod_cast Real.sq_sqrt hp.le

theorem rawKernel_origin (compact : Bool) (u : Affine) : rawKernel compact u 0 = 1 :=
  Drk.FPL.KernelJetCarrier.kernel_origin compact 3 u

theorem normalized_origin (compact : Bool) (u : Affine) :
    normalizedOverlap compact u 0 = ((Real.sqrt (diagonalKernel compact u))⁻¹ : ℝ) := by
  unfold normalizedOverlap
  rw [rawKernel_origin, rawKernel_origin, rawKernel_diagonal]
  simp only [Complex.one_re, Complex.ofReal_re, mul_one, one_div, Complex.ofReal_inv]

theorem normalized_origin_norm (compact : Bool) (u : Affine) :
    ‖normalizedOverlap compact u 0‖ = (Real.sqrt (diagonalKernel compact u))⁻¹ := by
  rw [normalized_origin, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

theorem normalized_origin_nonzero (compact : Bool) (u : Affine)
    (hu : AffineStabilizerMoment.Physical compact u) : normalizedOverlap compact u 0 ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [normalized_origin_norm]
  exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (diagonal_positive compact u hu)))

theorem radial_contrast (compact : Bool) (u : Affine) (hu : AffineStabilizerMoment.Physical compact u) :
    -Real.log ‖normalizedOverlap compact u 0‖ =
      (3 * AffineStabilizerMoment.realSign compact / 2) * Real.log (base compact u) := by
  rw [normalized_origin_norm, Real.log_inv, neg_neg,
    Real.log_sqrt (diagonal_positive compact u hu).le]
  cases compact <;> simp [diagonalKernel, AffineStabilizerMoment.realSign, Real.log_inv, Real.log_pow] <;> ring

theorem compact_radial_contrast (u : Affine) :
    -Real.log ‖normalizedOverlap true u 0‖ = (3 / 2 : ℝ) * Real.log (1 + RadialMoment.rho u ^ 2) := by
  simpa [base, AffineStabilizerMoment.realSign] using radial_contrast true u (AffineStabilizerMoment.compact_physical u)

theorem ball_physical (u : SignedMetricReadout.Ball) : AffineStabilizerMoment.Physical false u.val := by
  change 0 < 1 + AffineStabilizerMoment.realSign false * AffineStabilizerMoment.energy u.val
  rw [RadialMoment.energy_coordinates]
  simpa [AffineStabilizerMoment.realSign, sub_eq_add_neg] using sub_pos.mpr u.property

theorem noncompact_radial_contrast (u : SignedMetricReadout.Ball) :
    -Real.log ‖normalizedOverlap false u.val 0‖ =
      -(3 / 2 : ℝ) * Real.log (1 - RadialMoment.rho u.val ^ 2) := by
  simpa [base, AffineStabilizerMoment.realSign, sub_eq_add_neg, neg_div] using
    radial_contrast false u.val (ball_physical u)

/-- Secant is written as the literal reciprocal cosine. -/
theorem compact_log_readout (u : Affine) :
    -Real.log ‖normalizedOverlap true u 0‖ =
      3 * Real.log ((Real.cos (RadialMoment.compactRadius u / 2))⁻¹) := by
  have h := congrArg Real.log (RadialMoment.compact_radial_cos_sq u)
  rw [Real.log_pow, one_div, Real.log_inv] at h
  rw [compact_radial_contrast, Real.log_inv]
  norm_num at h
  linarith

theorem noncompact_log_readout (u : SignedMetricReadout.Ball) :
    -Real.log ‖normalizedOverlap false u.val 0‖ =
      3 * Real.log (Real.cosh (RadialMoment.noncompactRadius u / 2)) := by
  have h := congrArg Real.log (RadialMoment.noncompact_radial_cosh_sq u)
  rw [Real.log_pow, one_div, Real.log_inv] at h
  rw [noncompact_radial_contrast]
  norm_num at h
  linarith

theorem compact_sec_positive (u : Affine) : 0 < (Real.cos (RadialMoment.compactRadius u / 2))⁻¹ := by
  apply inv_pos.mpr
  apply Real.cos_pos_of_mem_Ioo
  have h := RadialMoment.compactRadius_mem u
  constructor <;> linarith [h.1, h.2, Real.pi_pos]

/-- The two source logarithmic identities, retaining their exact physical domains. -/
theorem radial_contrast_pair :
    (∀ u : Affine, -Real.log ‖normalizedOverlap true u 0‖ =
      (3 / 2 : ℝ) * Real.log (1 + RadialMoment.rho u ^ 2)) ∧
    (∀ u : SignedMetricReadout.Ball, -Real.log ‖normalizedOverlap false u.val 0‖ =
      -(3 / 2 : ℝ) * Real.log (1 - RadialMoment.rho u.val ^ 2)) :=
  ⟨compact_radial_contrast, noncompact_radial_contrast⟩

/-- CDI1280–1299. The radii are the already constructed actual metric radii;
actual isometric radial curves are supplied by RadialMoment. -/
theorem radial_geodesic_readouts :
    (∀ u : Affine, RadialMoment.rho u = Real.tan (RadialMoment.compactRadius u / 2) ∧
      -Real.log ‖normalizedOverlap true u 0‖ =
        3 * Real.log ((Real.cos (RadialMoment.compactRadius u / 2))⁻¹)) ∧
    (∀ u : SignedMetricReadout.Ball, RadialMoment.rho u.val = Real.tanh (RadialMoment.noncompactRadius u / 2) ∧
      -Real.log ‖normalizedOverlap false u.val 0‖ =
        3 * Real.log (Real.cosh (RadialMoment.noncompactRadius u / 2))) :=
  ⟨fun u => ⟨RadialMoment.rho_eq_tan_radius u, compact_log_readout u⟩,
   fun u => ⟨RadialMoment.rho_eq_tanh_radius u, noncompact_log_readout u⟩⟩

end Concise.RadialLogReadoutsDraft
