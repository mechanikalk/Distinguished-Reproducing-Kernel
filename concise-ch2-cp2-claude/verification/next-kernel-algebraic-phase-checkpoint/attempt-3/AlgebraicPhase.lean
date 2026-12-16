import Concise.NoncompactPairing

/-! Finite algebraic interpolation for cubic diagonal recovery.
This experimental successor is outside the fixed119-source integration. -/
noncomputable section
namespace Concise.AlgebraicPhase

/-- Six samples and a shared nonzero constant determine a quadratic whose
cube is measured. This step uses no continuity or neighborhood argument. -/
theorem quadratic_of_six_cube_samples (c a b d e : ℂ) (hc : c ≠ 0)
    (h1 : (c + a + b)^3 = (c + d + e)^3)
    (hm1 : (c - a + b)^3 = (c - d + e)^3)
    (h2 : (c + 2*a + 4*b)^3 = (c + 2*d + 4*e)^3)
    (hm2 : (c - 2*a + 4*b)^3 = (c - 2*d + 4*e)^3)
    (h3 : (c + 3*a + 9*b)^3 = (c + 3*d + 9*e)^3)
    (hm3 : (c - 3*a + 9*b)^3 = (c - 3*d + 9*e)^3) :
    a = d ∧ b = e := by
  have ha : a = d := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    linear_combination (45 * (h1 - hm1) - 9 * (h2 - hm2) + (h3 - hm3)) / 180
  subst d
  refine ⟨rfl, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  linear_combination (270 * (h1 + hm1) - 27 * (h2 + hm2) + 2 * (h3 + hm3)) / 1080

open ArbitraryHermitianGeometry HermitianCycles GenericTraceProjectors NoncompactPairing

/-- Six bounded samples replace the neighborhood argument. The common nonzero
anchor removes the scalar ambiguity without any continuity premise. -/
theorem form_eq_of_anchor_ball_cubes
    (B C : HermitianForm Homogeneous)
    (ha : B anchor anchor = C anchor anchor) (hc : C anchor anchor ≠ 0)
    (h : ∀ u : HyperbolicTopology.Ball,
      (B (affineLift u.val) (affineLift u.val)) ^ 3 =
        (C (affineLift u.val) (affineLift u.val)) ^ 3) : B = C := by
  apply PairingRecovery.form_eq_of_affine_diagonal
  intro u
  obtain ⟨t₀, ht₀, hp₀, _⟩ := opposite_scales_in_ball u
  let t : ℝ := t₀ / 3
  let e : ℝ := Complex.normSq (u 0) + Complex.normSq (u 1)
  have he : 0 ≤ e := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have ht : t ≠ 0 := div_ne_zero ht₀ (by norm_num)
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hbound : t₀ ^ 2 * e < 1 := by
    simpa [Pi.smul_apply, Complex.real_smul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← mul_add, e, sq] using hp₀
  have hball (k : ℝ) (hk : k ^ 2 ≤ 9) :
      Complex.normSq (((k*t) • u) 0) + Complex.normSq (((k*t) • u) 1) < 1 := by
    have hb : (k*t)^2 * e < 1 := calc
      (k*t)^2 * e = k^2 * (t^2 * e) := by ring
      _ ≤ 9 * (t^2 * e) := mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg t) he)
      _ = t₀^2 * e := by dsimp [t]; ring
      _ < 1 := hbound
    convert hb using 1 <;>
      simp [Pi.smul_apply, Complex.real_smul, Complex.normSq_mul,
        Complex.normSq_ofReal, e] <;> ring
  have sample (k : ℝ) (hk : k ^ 2 ≤ 9) :
      (C anchor anchor + (k : ℂ) * ((t : ℂ) * (B (tail u) anchor + B anchor (tail u))) +
        (k : ℂ)^2 * ((t : ℂ)^2 * B (tail u) (tail u)))^3 =
      (C anchor anchor + (k : ℂ) * ((t : ℂ) * (C (tail u) anchor + C anchor (tail u))) +
        (k : ℂ)^2 * ((t : ℂ)^2 * C (tail u) (tail u)))^3 := by
    have hz := h ⟨(k*t) • u, hball k hk⟩
    change (B (affineLift ((k*t) • u)) (affineLift ((k*t) • u)))^3 =
      (C (affineLift ((k*t) • u)) (affineLift ((k*t) • u)))^3 at hz
    rw [affine_diagonal_expand, affine_diagonal_expand, ha] at hz
    convert hz using 1 <;> push_cast <;> ring
  have coeff := quadratic_of_six_cube_samples (C anchor anchor)
    ((t : ℂ) * (B (tail u) anchor + B anchor (tail u))) ((t : ℂ)^2 * B (tail u) (tail u))
    ((t : ℂ) * (C (tail u) anchor + C anchor (tail u))) ((t : ℂ)^2 * C (tail u) (tail u)) hc
    (by convert sample 1 (by norm_num) using 1 <;> norm_num [sub_eq_add_neg])
    (by convert sample (-1) (by norm_num) using 1 <;> norm_num [sub_eq_add_neg])
    (by convert sample 2 (by norm_num) using 1 <;> norm_num [sub_eq_add_neg])
    (by convert sample (-2) (by norm_num) using 1 <;> norm_num [sub_eq_add_neg])
    (by convert sample 3 (by norm_num) using 1 <;> norm_num [sub_eq_add_neg])
    (by convert sample (-3) (by norm_num) using 1 <;> norm_num [sub_eq_add_neg])
  have hm := mul_left_cancel₀ htC coeff.1
  have hv := mul_left_cancel₀ (pow_ne_zero 2 htC) coeff.2
  have hB := affine_diagonal_expand B u 1
  have hC := affine_diagonal_expand C u 1
  rw [ha, hv, hm] at hB
  simpa only [one_smul] using hB.trans hC.symm

end Concise.AlgebraicPhase
