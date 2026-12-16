import RadialGeodesicDraft

/-! Whole source-shaped radial moment forms, with actual radial metric geodesics.
CDI3510–3529 inherits the radial scale specified at1280–1315. Compact radius
is twice CDI300's local compact distance; that source normalization discrepancy
is explicit. Independent Riemannian tensor compatibility remains separate. -/
noncomputable section
namespace Concise.RadialMomentDraft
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

end Concise.RadialMomentDraft
