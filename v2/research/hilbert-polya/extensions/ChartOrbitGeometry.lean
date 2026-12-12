import JointOrbitBoundedness

/-! The affine orbit of the point [1:1:1] sees both reciprocal arithmetic
weights. Its relative compactness in this chart tests both the response and
the compact kernel diagonal. -/

namespace CompactDualSpectrum

/-- The affine point [1:1:1] after n iterations of the arithmetic chart action. -/
noncomputable def mixedChartOrbit (s : ℂ) (t : ℝ) (n : ℕ) : CompactChart :=
  (arithmeticChartAction s t)^[n] (1, 1)

/-- Both exponential weights occur in the squared affine radius. -/
theorem mixedChartOrbit_radius (s : ℂ) (t : ℝ) (n : ℕ) :
    chartRadius (mixedChartOrbit s t n) =
      Real.exp ((2 * s.re - 1) * t) ^ n + Real.exp ((1 - 2 * s.re) * t) ^ n := by
  let a := (arithmeticPacketFrame s t) 0 0 / (arithmeticPacketFrame s t) 2 2
  let b := (arithmeticPacketFrame s t) 1 1 / (arithmeticPacketFrame s t) 2 2
  have ha : Complex.normSq a = arithmeticScaleReturn s (-t) := by
    have h := arithmeticChartAction_overlap s t (1, 0) (1, 0)
    simp only [arithmeticChartAction, chartOverlap, mul_one, mul_zero, star_zero,
      star_one, add_zero, Complex.star_def, Complex.mul_conj] at h
    exact_mod_cast h
  have hb : Complex.normSq b = arithmeticScaleReturn s t := by
    have h := arithmeticChartAction_overlap s t (0, 1) (0, 1)
    simp only [arithmeticChartAction, chartOverlap, mul_one, mul_zero, star_zero,
      star_one, zero_add, Complex.star_def, Complex.mul_conj] at h
    exact_mod_cast h
  rw [mixedChartOrbit, arithmeticChartAction_iterate]
  change Complex.normSq (a ^ n * 1) + Complex.normSq (b ^ n * 1) = _
  simp only [mul_one, map_pow, ha, hb, arithmeticScaleReturn_exp]
  rw [show (1 - 2 * s.re) * -t = (2 * s.re - 1) * t by ring]

/-- Compactness of the closure of this orbit in the affine chart is equivalent
to the critical-line condition, at any nonzero logarithmic scale. -/
theorem mixedChartOrbit_isCompact_closure_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    IsCompact (closure (Set.range (mixedChartOrbit s t))) ↔ s.re = 1 / 2 := by
  constructor
  · intro hc
    have hcont : Continuous chartRadius :=
      (Complex.continuous_normSq.comp continuous_fst).add
        (Complex.continuous_normSq.comp continuous_snd)
    obtain ⟨B, hB⟩ := hc.bddAbove_image hcont.continuousOn
    have hsum (n : ℕ) := hB ⟨_, subset_closure (Set.mem_range_self n), rfl⟩
    simp only [mixedChartOrbit_radius] at hsum
    have hle {x y : ℝ} (h : ∀ n : ℕ, Real.exp x ^ n + Real.exp y ^ n ≤ B) : x ≤ 0 := by
      by_contra! hx
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (Real.one_lt_exp_iff.mpr hx)
      linarith [h n, pow_nonneg (Real.exp_pos y).le n]
    have h₁ := hle hsum
    have h₂ := hle (fun n => (add_comm _ _).trans_le (hsum n))
    have hz : (2 * s.re - 1) * t = 0 := by nlinarith
    have he := (mul_eq_zero.mp hz).resolve_right ht
    linarith
  · intro hs
    apply (isCompact_closedBall (0 : CompactChart) 2).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    rintro _ ⟨n, rfl⟩
    let z := mixedChartOrbit s t n
    have hr : chartRadius z = 2 := by norm_num [z, mixedChartOrbit_radius, hs]
    change Complex.normSq z.1 + Complex.normSq z.2 = 2 at hr
    simp only [Complex.normSq_eq_norm_sq] at hr
    change dist z 0 ≤ 2
    rw [dist_zero_right, Prod.norm_def, max_le_iff]
    constructor <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

/-- At an actual arithmetic root the compact-containment condition for the
single mixed affine orbit is exactly the pair of bounds on the original action. -/
theorem mixedChartOrbit_isCompact_iff_joint_bounds (r : ArithmeticRoot) {t : ℝ} (ht : t ≠ 0) :
    IsCompact (closure (Set.range (mixedChartOrbit r.val t))) ↔
      (∃ B : ℝ, ∀ n, jointResponseCoefficient r t n ≤ B) ∧
      (∃ C : ℝ, ∀ n, jointKernelDiagonal r t n ≤ C) := by
  rw [mixedChartOrbit_isCompact_closure_iff _ ht, jointOrbit_bounded_iff_return r ht
    (k := 1) one_ne_zero, jointScaleStep_loop_iff r ht one_ne_zero]

/-- An exact fixed point for the arithmetic pullback of the original compact
kernel forces zero growth. Its mixed affine orbit has compact closure and
squared radius two at every iterate. -/
theorem admitted_pullback_geometry {s : ℂ} {t : ℝ} (ht : t ≠ 0)
    (h : Drk.ExactFixedPoint (compactKernelClosureProblem (arithmeticCoordinatePullback 1 s t))) :
    s.re = 1 / 2 ∧ (2 * s.re - 1) * t = 0 ∧
      IsCompact (closure (Set.range (mixedChartOrbit s t))) ∧
      ∀ n, chartRadius (mixedChartOrbit s t n) = 2 := by
  have hs := compactClosure_coordinate_pullback_forces_line s ht h.data
  refine ⟨hs, ?_, (mixedChartOrbit_isCompact_closure_iff s ht).mpr hs, ?_⟩
  · norm_num [hs]
  · intro n
    norm_num [mixedChartOrbit_radius, hs]

/-- At an admitted arithmetic root every joint iterate returns the original
kernel and response, with their observables at their initial values. -/
theorem admitted_root_joint_iterate {r : ArithmeticRoot} {t : ℝ} (ht : t ≠ 0)
    (h : Drk.ExactFixedPoint (compactKernelClosureProblem (arithmeticCoordinatePullback 1 r.val t)))
    (n : ℕ) :
    (jointScaleStep r.val t)^[n] (signedKernel 1, arithmeticKernelReadout (rootVector r)) =
        (signedKernel 1, arithmeticKernelReadout (rootVector r)) ∧
      jointResponseCoefficient r t n = 1 ∧ jointKernelDiagonal r t n = 8 := by
  have hs := (admitted_pullback_geometry ht h).1
  constructor
  · cases n with
    | zero => rfl
    | succ k => exact (jointScaleStep_loop_iff r ht (Nat.succ_ne_zero k)).mpr hs
  · norm_num [jointResponseCoefficient_eq, jointKernelDiagonal_eq, hs]

/-- Zeta reflection exchanges the two summands of the radius at each iterate. -/
theorem mixedChartOrbit_radius_one_sub (s : ℂ) (t : ℝ) (n : ℕ) :
    chartRadius (mixedChartOrbit (1 - s) t n) = chartRadius (mixedChartOrbit s t n) := by
  rw [mixedChartOrbit_radius, mixedChartOrbit_radius, Complex.sub_re, Complex.one_re,
    show 2 * (1 - s.re) - 1 = 1 - 2 * s.re by ring,
    show 1 - 2 * (1 - s.re) = 2 * s.re - 1 by ring, add_comm]

/-- At any nonzero scale, a parameter off the critical line escapes every
given radius in this affine chart, eventually and permanently. -/
theorem mixedChartOrbit_radius_tendsto_atTop (s : ℂ) {t : ℝ} (ht : t ≠ 0)
    (hs : s.re ≠ 1 / 2) :
    Filter.Tendsto (fun n ↦ chartRadius (mixedChartOrbit s t n)) Filter.atTop Filter.atTop := by
  have hrate : (2 * s.re - 1) * t ≠ 0 := mul_ne_zero (by intro h; apply hs; linarith) ht
  simp only [mixedChartOrbit_radius]
  rcases lt_or_gt_of_ne hrate with hneg | hpos
  · have h : 0 < (1 - 2 * s.re) * t := by nlinarith
    exact Filter.tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left (pow_nonneg (Real.exp_pos _).le n))
      (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr h))
  · exact Filter.tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (pow_nonneg (Real.exp_pos _).le n))
      (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr hpos))

/-- On the same arithmetic action, the smaller of the two squared coordinates
of a probe gives a lower bound for its radius relative to the mixed orbit. -/
theorem mixedChartOrbit_radius_le_probe (s : ℂ) (t : ℝ) (n : ℕ) (z : CompactChart) :
    chartRadius (mixedChartOrbit s t n) * min (Complex.normSq z.1) (Complex.normSq z.2) ≤
      chartRadius ((arithmeticChartAction s t)^[n] z) := by
  simp only [mixedChartOrbit, arithmeticChartAction_iterate, chartRadius, mul_one, map_mul, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Complex.normSq_nonneg _))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Complex.normSq_nonneg _))

/-- A bound uniform in the iterate at any one probe with nonzero coordinates
implies compact closure of the mixed orbit, even when the probe is elsewhere. -/
theorem mixedChartOrbit_isCompact_of_probe_bound (s : ℂ) {t : ℝ} (ht : t ≠ 0)
    (z : CompactChart) (hu : z.1 ≠ 0) (hv : z.2 ≠ 0) {B : ℝ}
    (hb : ∀ n : ℕ, chartRadius ((arithmeticChartAction s t)^[n] z) ≤ B) :
    IsCompact (closure (Set.range (mixedChartOrbit s t))) := by
  have hm := lt_min (Complex.normSq_pos.mpr hu) (Complex.normSq_pos.mpr hv)
  apply (mixedChartOrbit_isCompact_closure_iff s ht).mpr
  by_contra hs
  have he := mixedChartOrbit_radius_tendsto_atTop s ht hs
  obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.mp he)
    (B / min (Complex.normSq z.1) (Complex.normSq z.2) + 1)).exists
  have hbound := (le_div_iff₀ hm).mpr ((mixedChartOrbit_radius_le_probe s t n z).trans (hb n))
  linarith

/-- Compact closure in the specified affine chart, quantified directly over
all nontrivial Riemann zeta zeros, has exactly mathlib's RH as its content. -/
theorem riemannHypothesis_iff_zeta_zero_affine_compact_closure {t : ℝ} (ht : t ≠ 0) :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      IsCompact (closure (Set.range (mixedChartOrbit s t))) := by
  simp only [RiemannHypothesis, mixedChartOrbit_isCompact_closure_iff _ ht]

/-- The same projective packet acts at this strip parameter. Its orbit has
no compact closure in the affine chart. No arithmetic root is asserted. -/
theorem mixedChartOrbit_three_quarters_noncompact :
    ¬ IsCompact (closure (Set.range (mixedChartOrbit (3 / 4 + Complex.I) 1))) := by
  rw [mixedChartOrbit_isCompact_closure_iff _ one_ne_zero]
  norm_num

end CompactDualSpectrum

#print axioms CompactDualSpectrum.mixedChartOrbit_radius
#print axioms CompactDualSpectrum.mixedChartOrbit_isCompact_closure_iff
#print axioms CompactDualSpectrum.mixedChartOrbit_isCompact_iff_joint_bounds
#print axioms CompactDualSpectrum.admitted_pullback_geometry
#print axioms CompactDualSpectrum.admitted_root_joint_iterate
#print axioms CompactDualSpectrum.mixedChartOrbit_radius_one_sub
#print axioms CompactDualSpectrum.mixedChartOrbit_radius_tendsto_atTop
#print axioms CompactDualSpectrum.riemannHypothesis_iff_zeta_zero_affine_compact_closure
#print axioms CompactDualSpectrum.mixedChartOrbit_three_quarters_noncompact
#print axioms CompactDualSpectrum.mixedChartOrbit_radius_le_probe
#print axioms CompactDualSpectrum.mixedChartOrbit_isCompact_of_probe_bound
