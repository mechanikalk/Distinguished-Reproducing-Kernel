import RadialMomentDraft

/-! Actual radial isometric curves in the two constructed projective metrics.
The compact metric is the doubled normalization required by CDI3510–3529.
No independently specified Riemannian tensor is identified here. -/
noncomputable section
namespace Concise.RadialMomentDraft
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

end Concise.RadialMomentDraft
