import Concise.AffineStabilizerMoment
import Concise.SignedMetricReadout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! CDI3510–3529 radial moment forms, on the source's radial normalization.
The compact radial distance is twice the undoubled distance in CDI300–310.
The noncompact radial distance is the existing factor-two positive-ray metric.
No independent Riemannian tensor/path-length identification is asserted. -/
noncomputable section
namespace Concise.RadialMomentDraft
open HermitianCycles

def rho (u : Affine) : ℝ := ‖AffineStabilizerMoment.feature u‖

def moment (compact : Bool) (u : Affine) : ℂ :=
  AffineStabilizerMoment.affineMoment compact (AffineStabilizerMoment.centralFrame compact) u

def compactRadius (u : Affine) : ℝ := 2 * SignedMetricReadout.compactDistance 0 u

def origin : SignedMetricReadout.Ball := ⟨0, by norm_num⟩

def noncompactRadius (u : SignedMetricReadout.Ball) : ℝ := SignedMetricReadout.noncompactDistance origin u

theorem energy_eq (u : Affine) : AffineStabilizerMoment.energy u = rho u ^ 2 := rfl

theorem energy_coordinates (u : Affine) :
    AffineStabilizerMoment.energy u = Complex.normSq (u 0) + Complex.normSq (u 1) := by
  have h := congrArg Complex.re (AffineStabilizerMoment.tailPair_self u)
  simpa [AffineStabilizerMoment.tailPair, Drk.FPL.KernelJetCarrier.overlap, Fin.sum_univ_two,
    Complex.mul_conj, Complex.normSq_apply] using h.symm

theorem origin_modulus (compact : Bool) (u : Affine) :
    SignedMetricReadout.affineModulus compact 0 u =
      ((1 / (1 + AffineStabilizerMoment.realSign compact * rho u ^ 2) : ℝ) : ℂ) := by
  simp only [SignedMetricReadout.affineModulus]
  have h0 : signedDenominator compact 0 u = 1 := by
    simp [signedDenominator, Drk.FPL.KernelJetCarrier.overlap]
  have h00 : signedDenominator compact 0 0 = 1 := by
    simp [signedDenominator, Drk.FPL.KernelJetCarrier.overlap]
  rw [h0, h00, Complex.normSq_one, Complex.ofReal_one, one_mul,
    AffineStabilizerMoment.signedDenominator_eq_real, energy_eq]
  push_cast
  rfl

theorem radial_affine_formula (compact : Bool) (u : Affine) :
    moment compact u = ((rho u ^ 2 / (1 + AffineStabilizerMoment.realSign compact * rho u ^ 2) : ℝ) : ℂ) :=
  AffineStabilizerMoment.centralFrame_readout_real compact u

theorem compact_radial_cos_sq (u : Affine) :
    Real.cos (compactRadius u / 2) ^ 2 = 1 / (1 + rho u ^ 2) := by
  have h := SignedMetricReadout.compact_metric_readout 0 u
  rw [origin_modulus] at h
  have he := Complex.ofReal_injective h
  simpa [compactRadius, AffineStabilizerMoment.realSign] using he

theorem compact_radial_moment (u : Affine) :
    moment true u = ((Real.sin (compactRadius u / 2) ^ 2 : ℝ) : ℂ) := by
  rw [radial_affine_formula]
  congr 1
  simp only [show AffineStabilizerMoment.realSign true = 1 from rfl, one_mul]
  have hden : 1 + rho u ^ 2 ≠ 0 := by positivity
  have hc := compact_radial_cos_sq u
  have hs := Real.sin_sq_add_cos_sq (compactRadius u / 2)
  rw [eq_div_iff hden] at hc
  apply (div_eq_iff hden).2
  nlinarith

theorem noncompact_radial_cosh_sq (u : SignedMetricReadout.Ball) :
    Real.cosh (noncompactRadius u / 2) ^ 2 = 1 / (1 - rho u.val ^ 2) := by
  have h := SignedMetricReadout.noncompact_metric_readout origin u
  change ((Real.cosh (noncompactRadius u / 2) ^ 2 : ℝ) : ℂ) = SignedMetricReadout.affineModulus false 0 u.val at h
  rw [origin_modulus] at h
  have he := Complex.ofReal_injective h
  simpa [AffineStabilizerMoment.realSign] using he

theorem noncompact_radial_moment (u : SignedMetricReadout.Ball) :
    moment false u.val = ((Real.sinh (noncompactRadius u / 2) ^ 2 : ℝ) : ℂ) := by
  rw [radial_affine_formula]
  congr 1
  simp only [show AffineStabilizerMoment.realSign false = -1 from rfl, neg_mul, one_mul]
  change rho u.val ^ 2 / (1 - rho u.val ^ 2) = _
  have hu : rho u.val ^ 2 < 1 := by
    rw [← energy_eq, energy_coordinates]
    exact u.property
  have hden : 1 - rho u.val ^ 2 ≠ 0 := by linarith
  have hc := noncompact_radial_cosh_sq u
  have hs := Real.cosh_sq_sub_sinh_sq (noncompactRadius u / 2)
  rw [eq_div_iff hden] at hc
  apply (div_eq_iff hden).2
  nlinarith


/-- The source radial coordinate has the doubled compact normalization. -/
theorem compactRadius_eq_arctan (u : Affine) :
    compactRadius u = 2 * Real.arctan (rho u) := by
  have hd := SignedMetricReadout.compact_distance_branch 0 u
  have hc := compact_radial_cos_sq u
  have ha := Real.cos_sq_arctan (rho u)
  have hn : 0 ≤ Real.cos (SignedMetricReadout.compactDistance 0 u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hd.2⟩
  have he : Real.cos (SignedMetricReadout.compactDistance 0 u) = Real.cos (Real.arctan (rho u)) := by
    simp only [compactRadius, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc
    nlinarith [Real.cos_arctan_pos (rho u)]
  have ha0 : 0 ≤ Real.arctan (rho u) := Real.arctan_nonneg.mpr (norm_nonneg _)
  have hapi : Real.arctan (rho u) ≤ Real.pi :=
    (Real.arctan_lt_pi_div_two (rho u)).le.trans (by linarith [Real.pi_pos])
  have h := Real.injOn_cos ⟨hd.1, by linarith [Real.pi_pos]⟩ ⟨ha0, hapi⟩ he
  exact congrArg (fun t : ℝ => 2 * t) h

theorem rho_eq_tan_radius (u : Affine) :
    rho u = Real.tan (compactRadius u / 2) := by
  rw [compactRadius_eq_arctan]
  simp

theorem noncompactRadius_nonneg (u : SignedMetricReadout.Ball) : 0 ≤ noncompactRadius u :=
  SignedMetricReadout.noncompact_distance_nonneg origin u

theorem rho_eq_tanh_radius (u : SignedMetricReadout.Ball) :
    rho u.val = Real.tanh (noncompactRadius u / 2) := by
  have hc := noncompact_radial_cosh_sq u
  have hs := Real.cosh_sq_sub_sinh_sq (noncompactRadius u / 2)
  have hu : rho u.val ^ 2 < 1 := by
    rw [← energy_eq, energy_coordinates]
    exact u.property
  have hn : 0 ≤ noncompactRadius u / 2 := div_nonneg (noncompactRadius_nonneg u) (by norm_num)
  have hc0 := Real.cosh_pos (noncompactRadius u / 2)
  have hs0 := Real.sinh_nonneg_iff.mpr hn
  rw [eq_div_iff (by linarith : 1 - rho u.val ^ 2 ≠ 0)] at hc
  rw [Real.tanh_eq_sinh_div_cosh]
  have he : (Real.sinh (noncompactRadius u / 2) / Real.cosh (noncompactRadius u / 2)) ^ 2 = rho u.val ^ 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (ne_of_gt hc0))]
    nlinarith
  have hnon := div_nonneg hs0 hc0.le
  exact (sq_eq_sq₀ (show 0 ≤ rho u.val from norm_nonneg _) hnon).mp he.symm

/-- Actual scaled metric, not an assumed radial law. -/
@[reducible] def compactRadialMetric : MetricSpace CompactProjectionOptimality.Ray where
  dist X Y := 2 * CompactAngularDistance.angularDistance X Y
  dist_self X := by rw [CompactAngularDistance.angularDistance_self, mul_zero]
  dist_comm X Y := by rw [CompactAngularDistance.angularDistance_comm]
  dist_triangle X Y Z := by
    have h := CompactAngularDistance.angularDistance_triangle X Y Z
    linarith
  eq_of_dist_eq_zero := by
    intro X Y h
    apply (CompactAngularDistance.angularDistance_eq_zero X Y).mp
    linarith

theorem compactRadius_actual_dist (u : Affine) :
    letI : MetricSpace CompactProjectionOptimality.Ray := compactRadialMetric
    dist (SignedMetricReadout.compactPoint 0) (SignedMetricReadout.compactPoint u) = compactRadius u := rfl

theorem noncompactRadius_actual_dist (u : SignedMetricReadout.Ball) :
    letI : MetricSpace HyperbolicMetric.PositiveRay := HyperbolicMetric.positiveMetric
    dist (HyperbolicMetric.affinePoint origin.val origin.property)
      (HyperbolicMetric.affinePoint u.val u.property) = noncompactRadius u := rfl

end Concise.RadialMomentDraft
