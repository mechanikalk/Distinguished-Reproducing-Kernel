import Concise.AffineStabilizerMoment
import Concise.SignedMetricReadout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! CDI3510–3529 radial moment forms, on the source's radial normalization.
The compact radial distance is twice the undoubled distance in CDI300–310.
The noncompact radial distance is the existing factor-two positive-ray metric.
No independent Riemannian tensor/path-length identification is asserted. -/
noncomputable section
namespace Concise.RadialMoment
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

end Concise.RadialMoment

/-! Actual radial isometric curves in the two constructed projective metrics.
The compact metric is the doubled normalization required by CDI3510–3529.
No independently specified Riemannian tensor is identified here. -/
noncomputable section
namespace Concise.RadialMoment
open HermitianCycles

def radialLift (v : Affine) (a b : ℝ) : Homogeneous :=
  ![(a : ℂ), (b : ℂ) * v 0, (b : ℂ) * v 1]

theorem radialLift_pairing (compact : Bool) (v : Affine)
    (hv : AffineStabilizerMoment.energy v = 1) (a b c d : ℝ) :
    signedHermitian compact (radialLift v a b) (radialLift v c d) =
      ((a*c + AffineStabilizerMoment.realSign compact * b*d : ℝ) : ℂ) := by
  have h := AffineStabilizerMoment.tailPair_self v
  rw [hv] at h
  simp only [AffineStabilizerMoment.tailPair, Drk.FPL.KernelJetCarrier.overlap,
    Fin.sum_univ_two, Complex.ofReal_one] at h
  change v 0 * (starRingEnd ℂ) (v 0) + v 1 * (starRingEnd ℂ) (v 1) = 1 at h
  cases compact <;> simp [signedHermitian, radialLift, AffineStabilizerMoment.realSign]
  · linear_combination -((b:ℂ)*(d:ℂ)) * h
  · linear_combination ((b:ℂ)*(d:ℂ)) * h

def compactLift (v : Affine) (t : ℝ) : Homogeneous :=
  radialLift v (Real.cos (t/2)) (Real.sin (t/2))

def hyperbolicLift (v : Affine) (t : ℝ) : Homogeneous :=
  radialLift v (Real.cosh (t/2)) (Real.sinh (t/2))

theorem compactLift_pairing (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (s t : ℝ) :
    signedHermitian true (compactLift v s) (compactLift v t) = ((Real.cos ((s-t)/2) : ℝ) : ℂ) := by
  rw [compactLift, compactLift, radialLift_pairing true v hv]
  simp only [show AffineStabilizerMoment.realSign true = 1 from rfl, one_mul]
  rw [show (s-t)/2 = s/2-t/2 by ring, Real.cos_sub]

theorem hyperbolicLift_pairing (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (s t : ℝ) :
    signedHermitian false (hyperbolicLift v s) (hyperbolicLift v t) = ((Real.cosh ((s-t)/2) : ℝ) : ℂ) := by
  rw [hyperbolicLift, hyperbolicLift, radialLift_pairing false v hv]
  simp only [show AffineStabilizerMoment.realSign false = -1 from rfl, neg_mul, one_mul]
  rw [show (s-t)/2 = s/2-t/2 by ring, Real.cosh_sub]
  push_cast
  ring

theorem compactLift_unit (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    signedHermitian true (compactLift v t) (compactLift v t) = 1 := by
  rw [compactLift_pairing v hv]
  simp

theorem hyperbolicLift_unit (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    signedHermitian false (hyperbolicLift v t) (hyperbolicLift v t) = 1 := by
  rw [hyperbolicLift_pairing v hv]
  simp

theorem compactLift_nonzero (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    compactLift v t ≠ 0 := by
  intro hz
  have h := compactLift_unit v hv t
  rw [hz] at h
  simp [signedHermitian] at h

theorem hyperbolicLift_positive (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    HyperbolicPositiveCone.Positive (hyperbolicLift v t) := by
  rw [HyperbolicPositiveCone.positive_iff, hyperbolicLift_unit v hv]
  norm_num

def compactCurve (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    CompactProjectionOptimality.Ray := Projectivization.mk ℂ (compactLift v t) (compactLift_nonzero v hv t)

def hyperbolicCurve (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    HyperbolicMetric.PositiveRay := HyperbolicMetric.mk (hyperbolicLift v t) (hyperbolicLift_positive v hv t)

theorem compactLift_energy (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    CompactProjectionOptimality.energy (compactLift v t) = 1 := by
  apply Complex.ofReal_injective
  rw [← CompactProjectionOptimality.diagonal_eq_energy, compactLift_unit v hv, Complex.ofReal_one]

theorem hyperbolicLift_energy (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    HyperbolicPositiveCone.energy (hyperbolicLift v t) = 1 := by
  apply Complex.ofReal_injective
  rw [← HyperbolicPositiveCone.diagonal_eq_energy, hyperbolicLift_unit v hv, Complex.ofReal_one]

theorem compactCurve_overlap (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (s t : ℝ) :
    CompactProjectionOptimality.overlap (compactCurve v hv s) (compactCurve v hv t) = Real.cos ((s-t)/2)^2 := by
  change CompactProjectionOptimality.realPair (compactLift v s) (compactLift v t) = _
  rw [CompactProjectionOptimality.realPair, compactLift_energy v hv s, compactLift_energy v hv t,
    compactLift_pairing v hv]
  simp only [one_mul, div_one, Complex.normSq_ofReal, pow_two]

theorem hyperbolicCurve_overlap (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (s t : ℝ) :
    HyperbolicMetric.rayOverlap (hyperbolicCurve v hv s).val (hyperbolicCurve v hv t).val = Real.cosh ((s-t)/2)^2 := by
  change HyperbolicPositiveCone.realPair (hyperbolicLift v s) (hyperbolicLift v t) = _
  rw [HyperbolicPositiveCone.realPair, hyperbolicLift_energy v hv s, hyperbolicLift_energy v hv t,
    hyperbolicLift_pairing v hv]
  simp only [one_mul, div_one, Complex.normSq_ofReal, pow_two]

theorem compactCurve_distance (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 Real.pi) (ht : t ∈ Set.Icc 0 Real.pi) :
    letI : MetricSpace CompactProjectionOptimality.Ray := compactRadialMetric
    dist (compactCurve v hv s) (compactCurve v hv t) = |s-t| := by
  change 2 * Real.arccos (Real.sqrt (CompactProjectionOptimality.overlap _ _)) = _
  rw [compactCurve_overlap v hv]
  have ha : |s-t| ≤ Real.pi := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [ht.1, hs.2]⟩
  have hb : |(s-t)/2| ≤ Real.pi/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  rw [← Real.cos_abs ((s-t)/2), Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [abs_nonneg ((s-t)/2), Real.pi_pos], hb⟩),
    Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem hyperbolicCurve_distance (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (s t : ℝ) :
    letI : MetricSpace HyperbolicMetric.PositiveRay := HyperbolicMetric.positiveMetric
    dist (hyperbolicCurve v hv s) (hyperbolicCurve v hv t) = |s-t| := by
  change 2 * Real.arcosh (Real.sqrt (HyperbolicMetric.rayOverlap _ _)) = _
  rw [hyperbolicCurve_overlap v hv, ← Real.cosh_abs ((s-t)/2),
    Real.sqrt_sq (Real.cosh_pos _).le, Real.arcosh_cosh (abs_nonneg _)]
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring


theorem energy_smul (a : ℂ) (v : Affine) :
    AffineStabilizerMoment.energy (a • v) = Complex.normSq a * AffineStabilizerMoment.energy v := by
  rw [energy_coordinates, energy_coordinates]
  simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_add]

theorem compactCurve_affine (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ)
    (ht : t ∈ Set.Ico 0 Real.pi) :
    compactCurve v hv t = SignedMetricReadout.compactPoint ((Real.tan (t/2) : ℂ) • v) := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(Real.cos (t/2) : ℂ), ?_⟩
  have hcos : Real.cos (t/2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩).ne'
  have hsc : (Real.cos (t/2) : ℂ) * (Real.tan (t/2) : ℂ) = (Real.sin (t/2) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_comm, Real.tan_mul_cos hcos]
  ext i
  fin_cases i
  · change (Real.cos (t/2) : ℂ) * 1 = (Real.cos (t/2) : ℂ)
    exact mul_one _
  · change (Real.cos (t/2) : ℂ) * ((Real.tan (t/2) : ℂ) * v 0) = (Real.sin (t/2) : ℂ) * v 0
    rw [← mul_assoc, hsc]
  · change (Real.cos (t/2) : ℂ) * ((Real.tan (t/2) : ℂ) * v 1) = (Real.sin (t/2) : ℂ) * v 1
    rw [← mul_assoc, hsc]

theorem hyperbolicCurve_ball (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    Complex.normSq (((Real.tanh (t/2) : ℂ) • v) 0) +
      Complex.normSq (((Real.tanh (t/2) : ℂ) • v) 1) < 1 := by
  rw [← energy_coordinates, energy_smul, hv, mul_one, Complex.normSq_ofReal]
  simpa only [pow_two] using Real.tanh_sq_lt_one (t/2)

theorem hyperbolicCurve_affine (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) (t : ℝ) :
    hyperbolicCurve v hv t = HyperbolicMetric.affinePoint ((Real.tanh (t/2) : ℂ) • v)
      (hyperbolicCurve_ball v hv t) := by
  apply Subtype.ext
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(Real.cosh (t/2) : ℂ), ?_⟩
  have hsc : (Real.cosh (t/2) : ℂ) * (Real.tanh (t/2) : ℂ) = (Real.sinh (t/2) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  ext i
  fin_cases i
  · change (Real.cosh (t/2) : ℂ) * 1 = (Real.cosh (t/2) : ℂ)
    exact mul_one _
  · change (Real.cosh (t/2) : ℂ) * ((Real.tanh (t/2) : ℂ) * v 0) = (Real.sinh (t/2) : ℂ) * v 0
    rw [← mul_assoc, hsc]
  · change (Real.cosh (t/2) : ℂ) * ((Real.tanh (t/2) : ℂ) * v 1) = (Real.sinh (t/2) : ℂ) * v 1
    rw [← mul_assoc, hsc]

end Concise.RadialMoment

/-! Whole source-shaped radial moment forms, with actual radial metric geodesics.
CDI3510–3529 inherits the radial scale specified at1280–1315. Compact radius
is twice CDI300's local compact distance; that source normalization discrepancy
is explicit. Independent Riemannian tensor compatibility remains separate. -/
noncomputable section
namespace Concise.RadialMoment
open HermitianCycles

theorem exists_unit_direction (u : Affine) :
    ∃ v : Affine, AffineStabilizerMoment.energy v = 1 ∧ u = (rho u : ℂ) • v := by
  by_cases h : rho u = 0
  · have hu : u = 0 := by
      have hf := norm_eq_zero.mp h
      exact congrArg WithLp.ofLp hf
    refine ⟨![1, 0], ?_, ?_⟩
    · rw [energy_coordinates]
      norm_num
    · rw [h, Complex.ofReal_zero, zero_smul]
      exact hu
  · have hc : (rho u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    refine ⟨(rho u : ℂ)⁻¹ • u, ?_, ?_⟩
    · rw [energy_smul, Complex.normSq_inv, Complex.normSq_ofReal, energy_eq, pow_two]
      exact inv_mul_cancel₀ (mul_ne_zero h h)
    · rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem compactRadius_mem (u : Affine) : compactRadius u ∈ Set.Ico 0 Real.pi := by
  rw [compactRadius_eq_arctan]
  have hn : 0 ≤ Real.arctan (rho u) := Real.arctan_nonneg.mpr (norm_nonneg _)
  exact ⟨by positivity, by linarith [Real.arctan_lt_pi_div_two (rho u)]⟩

theorem compactCurve_zero (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) :
    compactCurve v hv 0 = SignedMetricReadout.compactPoint 0 := by
  rw [compactCurve_affine v hv 0 ⟨le_rfl, Real.pi_pos⟩]
  simp

theorem hyperbolicCurve_zero (v : Affine) (hv : AffineStabilizerMoment.energy v = 1) :
    hyperbolicCurve v hv 0 = HyperbolicMetric.affinePoint origin.val origin.property := by
  rw [hyperbolicCurve_affine v hv 0]
  apply Subtype.ext
  congr 1
  simp [origin]

theorem compact_radial_geodesic (u : Affine) :
    letI : MetricSpace CompactProjectionOptimality.Ray := compactRadialMetric
    ∃ γ : ℝ → CompactProjectionOptimality.Ray,
      γ 0 = SignedMetricReadout.compactPoint 0 ∧
      γ (compactRadius u) = SignedMetricReadout.compactPoint u ∧
      Isometry (fun t : Set.Icc 0 (compactRadius u) => γ t.val) := by
  letI : MetricSpace CompactProjectionOptimality.Ray := compactRadialMetric
  obtain ⟨v, hv, hu⟩ := exists_unit_direction u
  refine ⟨compactCurve v hv, compactCurve_zero v hv, ?_, ?_⟩
  · rw [compactCurve_affine v hv _ (compactRadius_mem u), ← rho_eq_tan_radius, ← hu]
  · apply Isometry.of_dist_eq
    intro s t
    have h := compactRadius_mem u
    simpa only [Subtype.dist_eq, Real.dist_eq] using
      compactCurve_distance v hv s.val t.val ⟨s.property.1, s.property.2.trans h.2.le⟩
        ⟨t.property.1, t.property.2.trans h.2.le⟩

theorem hyperbolic_radial_geodesic (u : SignedMetricReadout.Ball) :
    letI : MetricSpace HyperbolicMetric.PositiveRay := HyperbolicMetric.positiveMetric
    ∃ γ : ℝ → HyperbolicMetric.PositiveRay,
      γ 0 = HyperbolicMetric.affinePoint origin.val origin.property ∧
      γ (noncompactRadius u) = HyperbolicMetric.affinePoint u.val u.property ∧
      Isometry γ := by
  letI : MetricSpace HyperbolicMetric.PositiveRay := HyperbolicMetric.positiveMetric
  obtain ⟨v, hv, hu⟩ := exists_unit_direction u.val
  refine ⟨hyperbolicCurve v hv, hyperbolicCurve_zero v hv, ?_, ?_⟩
  · have he : (Real.tanh (noncompactRadius u / 2) : ℂ) • v = u.val := by
      rw [← rho_eq_tanh_radius]
      exact hu.symm
    simpa only [he] using hyperbolicCurve_affine v hv (noncompactRadius u)
  · apply Isometry.of_dist_eq
    intro s t
    simpa only [Real.dist_eq] using hyperbolicCurve_distance v hv s t

/-- CDI3510–3529, all three displayed formula groups and both radial coordinate
relations. The moments are actual projective trace moments, the frame norm is
L2, and the radii have the source's explicit compact-double/hyperbolic scale.
The existence of unit-speed radial metric geodesics is proved separately above. -/
theorem radial_moment_forms :
    (∀ compact : Bool, ∀ u : Affine, AffineStabilizerMoment.Physical compact u →
      moment compact u = ((rho u ^ 2 / (1 + AffineStabilizerMoment.realSign compact * rho u ^ 2) : ℝ) : ℂ)) ∧
    (∀ u : Affine,
      moment true u = ((rho u ^ 2 / (1 + rho u ^ 2) : ℝ) : ℂ) ∧
      moment true u = ((Real.sin (compactRadius u / 2) ^ 2 : ℝ) : ℂ) ∧
      rho u = Real.tan (compactRadius u / 2)) ∧
    (∀ u : SignedMetricReadout.Ball,
      moment false u.val = ((rho u.val ^ 2 / (1 - rho u.val ^ 2) : ℝ) : ℂ) ∧
      moment false u.val = ((Real.sinh (noncompactRadius u / 2) ^ 2 : ℝ) : ℂ) ∧
      rho u.val = Real.tanh (noncompactRadius u / 2)) := by
  refine ⟨fun compact u _ => radial_affine_formula compact u, ?_, ?_⟩
  · intro u
    refine ⟨?_, compact_radial_moment u, rho_eq_tan_radius u⟩
    simpa [AffineStabilizerMoment.realSign] using radial_affine_formula true u
  · intro u
    refine ⟨?_, noncompact_radial_moment u, rho_eq_tanh_radius u⟩
    simpa [AffineStabilizerMoment.realSign] using radial_affine_formula false u.val

end Concise.RadialMoment
