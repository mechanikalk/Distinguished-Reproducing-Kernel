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
      star_one, zero_mul, zero_add, add_zero, Complex.star_def, Complex.mul_conj] at h
    exact_mod_cast h
  have hb : Complex.normSq b = arithmeticScaleReturn s t := by
    have h := arithmeticChartAction_overlap s t (0, 1) (0, 1)
    simp only [arithmeticChartAction, chartOverlap, mul_one, mul_zero, star_zero,
      star_one, zero_mul, zero_add, add_zero, Complex.star_def, Complex.mul_conj] at h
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
#print axioms CompactDualSpectrum.mixedChartOrbit_three_quarters_noncompact
