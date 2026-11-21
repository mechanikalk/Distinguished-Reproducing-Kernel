import TwoSidedClosure

/-!
# Bounds on the joint kernel and response orbit

Both observables are evaluated on the same forward iterates. The normalized
constant response coefficient grows on one side of the line, and the compact
kernel diagonal grows on the other. The bounds may depend on the root and
the scale. Each bound must hold for every iteration count.
-/

namespace CompactDualSpectrum

/-- The real constant coefficient of the response after `n` joint steps. -/
noncomputable def jointResponseCoefficient (r : ArithmeticRoot) (t : ℝ) (n : ℕ) : ℝ :=
  (PowerSeries.coeff 0 ((jointScaleStep r.val t)^[n]
    (signedKernel 1, arithmeticKernelReadout (rootVector r))).2).re

/-- The real compact kernel diagonal at the fixed probe after `n` joint steps. -/
noncomputable def jointKernelDiagonal (r : ArithmeticRoot) (t : ℝ) (n : ℕ) : ℝ :=
  (((jointScaleStep r.val t)^[n] (signedKernel 1, arithmeticKernelReadout (rootVector r))).1
    (0, 1) (0, 1)).re

theorem jointResponseCoefficient_eq (r : ArithmeticRoot) (t : ℝ) (n : ℕ) :
    jointResponseCoefficient r t n = Real.exp ((2 * r.val.re - 1) * t) ^ n := by
  simp only [jointResponseCoefficient, jointScaleStep, Prod.map_iterate, Prod.map_apply,
    twoSidedStep_iterate, map_smul, arithmeticKernelReadout_normalized, smul_eq_mul,
    mul_one, Complex.ofReal_re, scaleCharacter_normSq]

theorem jointKernelDiagonal_eq (r : ArithmeticRoot) (t : ℝ) (n : ℕ) :
    jointKernelDiagonal r t n = (1 + Real.exp ((1 - 2 * r.val.re) * t) ^ n) ^ 3 := by
  simp only [jointKernelDiagonal, jointScaleStep, Prod.map_iterate, Prod.map_apply,
    arithmeticCoordinatePullback_iterate_probe, arithmeticScaleReturn_exp]

private theorem bounded_powers_iff {a : ℝ} (ha : 0 ≤ a) :
    (∃ B : ℝ, ∀ n : ℕ, a ^ n ≤ B) ↔ a ≤ 1 := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    exact (hB n).not_gt hn
  · exact fun h ↦ ⟨1, fun _ ↦ pow_le_one₀ ha h⟩

theorem jointResponseCoefficient_bounded_iff (r : ArithmeticRoot) (t : ℝ) :
    (∃ B : ℝ, ∀ n, jointResponseCoefficient r t n ≤ B) ↔ (2 * r.val.re - 1) * t ≤ 0 := by
  simp only [jointResponseCoefficient_eq, bounded_powers_iff (Real.exp_pos _).le,
    Real.exp_le_one_iff]

theorem jointKernelDiagonal_bounded_iff (r : ArithmeticRoot) (t : ℝ) :
    (∃ B : ℝ, ∀ n, jointKernelDiagonal r t n ≤ B) ↔ (1 - 2 * r.val.re) * t ≤ 0 := by
  let a := Real.exp ((1 - 2 * r.val.re) * t)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  rw [← Real.exp_le_one_iff, ← bounded_powers_iff ha]
  simp only [jointKernelDiagonal_eq]
  change (∃ B : ℝ, ∀ n : ℕ, (1 + a ^ n) ^ 3 ≤ B) ↔ ∃ C : ℝ, ∀ n : ℕ, a ^ n ≤ C
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun n ↦ le_trans ?_ (hB n)⟩
    have hy : 0 ≤ a ^ n := pow_nonneg ha n
    nlinarith [sq_nonneg (a ^ n), pow_nonneg hy 3]
  · rintro ⟨C, hC⟩
    exact ⟨(1 + C) ^ 3, fun n ↦ pow_le_pow_left₀ (by positivity) (by linarith [hC n]) 3⟩

/-- Upper bounds for both forward-orbit observables are equivalent to exact
return of the entire joint state at any specified positive iteration count. -/
theorem jointOrbit_bounded_iff_return (r : ArithmeticRoot) {t : ℝ} (ht : t ≠ 0)
    {k : ℕ} (hk : k ≠ 0) :
    ((∃ B : ℝ, ∀ n, jointResponseCoefficient r t n ≤ B) ∧
      (∃ C : ℝ, ∀ n, jointKernelDiagonal r t n ≤ C)) ↔
      (jointScaleStep r.val t)^[k] (signedKernel 1, arithmeticKernelReadout (rootVector r)) =
        (signedKernel 1, arithmeticKernelReadout (rootVector r)) := by
  rw [jointResponseCoefficient_bounded_iff, jointKernelDiagonal_bounded_iff,
    jointScaleStep_loop_iff r ht hk]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hz : (2 * r.val.re - 1) * t = 0 := by nlinarith
    have h := (mul_eq_zero.mp hz).resolve_right ht
    linarith
  · intro h
    norm_num [h]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.jointResponseCoefficient_eq
#print axioms CompactDualSpectrum.jointKernelDiagonal_eq
#print axioms CompactDualSpectrum.jointResponseCoefficient_bounded_iff
#print axioms CompactDualSpectrum.jointKernelDiagonal_bounded_iff
#print axioms CompactDualSpectrum.jointOrbit_bounded_iff_return
