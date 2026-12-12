import ChartOrbitGeometry

/-! The functional equation pairs each Riemann zeta root with its reflected
root. Along these two orbits, the kernel diagonal at one root is determined
by the constant response coefficient at the other. -/

namespace CompactDualSpectrum

/-- At every arithmetic root and scale, at least one observable stays at
or below its initial value through every iteration. -/
theorem response_le_one_or_kernel_le_eight (r : ArithmeticRoot) (t : ℝ) :
    (∀ n, jointResponseCoefficient r t n ≤ 1) ∨ (∀ n, jointKernelDiagonal r t n ≤ 8) := by
  rcases le_total ((2 * r.val.re - 1) * t) 0 with h | h
  · left
    intro n
    rw [jointResponseCoefficient_eq]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr h)
  · right
    intro n
    rw [jointKernelDiagonal_eq]
    have h' : (1 - 2 * r.val.re) * t ≤ 0 := by nlinarith
    have hn : Real.exp ((1 - 2 * r.val.re) * t) ^ n ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr h')
    calc
      (1 + Real.exp ((1 - 2 * r.val.re) * t) ^ n) ^ 3 ≤ (2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 8 := by norm_num

/-- Reflection lifts a zero of the Riemann factor to another actual arithmetic root. -/
theorem exists_reflected_zeta_root (r : ArithmeticRoot) (hz : riemannZeta r.val = 0) :
    ∃ q : ArithmeticRoot, q.val = 1 - r.val ∧ riemannZeta q.val = 0 := by
  have hs := r.property.1
  have hs' : 1 - r.val ∈ criticalStrip := by
    change 0 < (1 - r.val).re ∧ (1 - r.val).re < 1
    rw [Complex.sub_re, Complex.one_re]
    constructor <;> linarith [hs.1, hs.2]
  have h0 : r.val ≠ 0 := by intro h; have := hs.1; simp [h] at this
  have h0' : 1 - r.val ≠ 0 := by intro h; have := hs'.1; simp [h] at this
  rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff] at hz
  have hΛ := hz.resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hs.1)
  have hz' : riemannZeta (1 - r.val) = 0 := by
    rw [riemannZeta_def_of_ne_zero h0', completedRiemannZeta_one_sub, hΛ, zero_div]
  have hXi := (arithmeticXi_zero_iff hs').mpr (by simp [gaussianZeta, hz'])
  exact ⟨⟨1 - r.val, hs', hXi⟩, rfl, hz'⟩

/-- The two reflected observables agree after the affine shift and cubic kernel power. -/
theorem jointKernelDiagonal_eq_reflectedResponse (r q : ArithmeticRoot)
    (href : q.val = 1 - r.val) (t : ℝ) (n : ℕ) :
    jointKernelDiagonal r t n = (1 + jointResponseCoefficient q t n) ^ 3 := by
  rw [jointKernelDiagonal_eq, jointResponseCoefficient_eq, href, Complex.sub_re, Complex.one_re,
    show 2 * (1 - r.val.re) - 1 = 1 - 2 * r.val.re by ring]

private theorem reflectedBound (r q : ArithmeticRoot) (href : q.val = 1 - r.val) (t : ℝ) :
    (∃ B : ℝ, ∀ n, jointKernelDiagonal r t n ≤ B) ↔
    (∃ C : ℝ, ∀ n, jointResponseCoefficient q t n ≤ C) := by
  rw [jointKernelDiagonal_bounded_iff, jointResponseCoefficient_bounded_iff, href,
    Complex.sub_re, Complex.one_re, show 2 * (1 - r.val.re) - 1 = 1 - 2 * r.val.re by ring]

/-- A bound on either observable over every Riemann-root orbit gives a bound
on the other at every root, at the same scale. Bounds may vary by root. -/
theorem allZetaResponseBounds_iff_allZetaKernelBounds (t : ℝ) :
    (∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      ∃ B : ℝ, ∀ n, jointResponseCoefficient r t n ≤ B) ↔
    (∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      ∃ C : ℝ, ∀ n, jointKernelDiagonal r t n ≤ C) := by
  constructor
  · intro h r hz
    obtain ⟨q, href, hq⟩ := exists_reflected_zeta_root r hz
    exact (reflectedBound r q href t).mpr (h q hq)
  · intro h r hz
    obtain ⟨q, href, hq⟩ := exists_reflected_zeta_root r hz
    have href' : r.val = 1 - q.val := by rw [href]; ring
    exact (reflectedBound q r href' t).mp (h q hq)

/-- At any fixed nonzero scale, controlling the response coefficients on all
Riemann-root orbits is equivalent to classical RH. -/
theorem riemannHypothesis_iff_allZetaResponseBounds {t : ℝ} (ht : t ≠ 0) :
    RiemannHypothesis ↔ ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      ∃ B : ℝ, ∀ n, jointResponseCoefficient r t n ≤ B := by
  rw [← two_sided_closure_iff_RH ht]
  constructor
  · intro h r hz
    have hr := (twoSidedStep_return_iff r.val ht (arithmeticKernelReadout_ne_zero r)).mp (h r hz)
    apply (jointResponseCoefficient_bounded_iff r t).mpr
    norm_num [hr]
  · intro h r hz
    have hk := (allZetaResponseBounds_iff_allZetaKernelBounds t).mp h r hz
    have hret := (jointOrbit_bounded_iff_return r ht (k := 1) one_ne_zero).mp ⟨h r hz, hk⟩
    exact (twoSidedStep_return_iff r.val ht (arithmeticKernelReadout_ne_zero r)).mpr
      ((jointScaleStep_loop_iff r ht (n := 1) one_ne_zero).mp hret)

/-- The same equivalence holds for the compact kernel diagonal alone. -/
theorem riemannHypothesis_iff_allZetaKernelBounds {t : ℝ} (ht : t ≠ 0) :
    RiemannHypothesis ↔ ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      ∃ C : ℝ, ∀ n, jointKernelDiagonal r t n ≤ C :=
  (riemannHypothesis_iff_allZetaResponseBounds ht).trans (allZetaResponseBounds_iff_allZetaKernelBounds t)

/-- Failure of compactness at an actual nontrivial zero supplies a right-half-strip
zero, either the original zero or its functional-equation partner. -/
theorem right_strip_zero_of_noncompact {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) {t : ℝ} (ht : t ≠ 0)
    (h : ¬ IsCompact (closure (Set.range (mixedChartOrbit s t)))) :
    ∃ w : ℂ, (w = s ∨ w = 1 - s) ∧ 1 / 2 < w.re ∧ w.re < 1 ∧ riemannZeta w = 0 := by
  let r : ArithmeticRoot := ⟨s, arithmetic_coverage hz hnt⟩
  have hs := (mixedChartOrbit_isCompact_closure_iff s ht).not.mp h
  rcases lt_or_gt_of_ne hs with hlo | hhi
  · obtain ⟨q, hq, hzero⟩ := exists_reflected_zeta_root r hz
    have hqr : q.val.re = 1 - s.re := by simp [hq, r]
    exact ⟨q.val, Or.inr hq, by linarith, q.property.1.2, hzero⟩
  · exact ⟨s, Or.inl rfl, hhi, r.property.1.2, hz⟩

/-- The zero equation alone places the radius strictly below the boundary
exponential scale, in the sense of a ratio tending to zero. -/
theorem zeta_zero_radius_over_strip_scale {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto (fun n : ℕ => chartRadius (mixedChartOrbit s t n) / (Real.exp |t|) ^ n)
      Filter.atTop (nhds 0) := by
  have hstrip := nontrivial_zero_mem_strip hz hnt
  have hcoef : |2 * s.re - 1| < 1 := abs_lt.mpr ⟨by linarith [hstrip.1], by linarith [hstrip.2]⟩
  have ha : |(2 * s.re - 1) * t| < |t| := by
    rw [abs_mul]
    simpa using mul_lt_mul_of_pos_right hcoef (abs_pos.mpr ht)
  have hle := abs_lt.mp ha
  have hpow {x : ℝ} (hx : x < |t|) :
      Filter.Tendsto (fun n : ℕ => (Real.exp x / Real.exp |t|) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr hx))
  have h := (hpow hle.2).add (hpow (show (1 - 2 * s.re) * t < |t| by linarith [hle.1]))
  simpa only [mixedChartOrbit_radius, add_div, div_pow, add_zero] using h

end CompactDualSpectrum

#print axioms CompactDualSpectrum.response_le_one_or_kernel_le_eight
#print axioms CompactDualSpectrum.exists_reflected_zeta_root
#print axioms CompactDualSpectrum.jointKernelDiagonal_eq_reflectedResponse
#print axioms CompactDualSpectrum.allZetaResponseBounds_iff_allZetaKernelBounds
#print axioms CompactDualSpectrum.riemannHypothesis_iff_allZetaResponseBounds
#print axioms CompactDualSpectrum.riemannHypothesis_iff_allZetaKernelBounds
#print axioms CompactDualSpectrum.right_strip_zero_of_noncompact
#print axioms CompactDualSpectrum.zeta_zero_radius_over_strip_scale
