import SelbergZeta.EulerProduct

/-!
A genus-one canonical product in a spectral variable. Square summability of the
coefficients gives an entire function, including at its prescribed zeros.
This constructs an analytic object; identifying it with a completed Selberg zeta
function requires the trace formula and normalization and is not assumed here.
-/

noncomputable section

open Complex Filter Topology

namespace SelbergZeta

variable {I : Type*}

def canonicalFactor (w : ℂ) : ℂ := (1 - w) * Complex.exp w

def canonicalProduct (a : I → ℂ) (z : ℂ) : ℂ := ∏' i, canonicalFactor (a i * z)

theorem canonicalFactor_eq_zero_iff (w : ℂ) : canonicalFactor w = 0 ↔ w = 1 := by
  simp only [canonicalFactor, mul_eq_zero, Complex.exp_ne_zero, or_false, sub_eq_zero]
  exact eq_comm

/-- A global quadratic estimate, valid without restricting the argument to a disk. -/
theorem norm_canonicalFactor_sub_one (w : ℂ) :
    ‖canonicalFactor w - 1‖ ≤ 2 * ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have h1 : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  have h2 : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
    simpa [Finset.sum_range_succ, sub_sub] using
      Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
  have he : canonicalFactor w - 1 =
      (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) := by
    unfold canonicalFactor
    ring
  rw [he]
  calc
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w * (Complex.exp w - 1)‖ := norm_sub_le _ _
    _ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ + ‖w‖ * (‖w‖ * Real.exp ‖w‖) := by
      rw [norm_mul]
      exact add_le_add h2 (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    _ = _ := by ring

theorem norm_le_one_add_tsum_sq (a : I → ℂ) (ha : Summable fun i ↦ ‖a i‖ ^ 2) (i : I) :
    ‖a i‖ ≤ 1 + ∑' j, ‖a j‖ ^ 2 := by
  have hi := ha.le_tsum i (fun j _ ↦ sq_nonneg ‖a j‖)
  nlinarith [sq_nonneg (‖a i‖ - 1 / 2)]

theorem canonicalFactor_bound_on_ball (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) {R : ℝ}
    {z : ℂ} (hz : ‖z‖ ≤ R) (i : I) :
    ‖canonicalFactor (a i * z) - 1‖ ≤
      (2 * R ^ 2 * Real.exp ((1 + ∑' j, ‖a j‖ ^ 2) * R)) * ‖a i‖ ^ 2 := by
  have hA := norm_le_one_add_tsum_sq a ha i
  have hAz : ‖a i * z‖ ≤ (1 + ∑' j, ‖a j‖ ^ 2) * R := by
    rw [norm_mul]
    exact mul_le_mul hA hz (norm_nonneg _) (by positivity)
  calc
    _ ≤ 2 * ‖a i * z‖ ^ 2 * Real.exp ‖a i * z‖ := norm_canonicalFactor_sub_one _
    _ ≤ 2 * (‖a i‖ * R) ^ 2 * Real.exp ((1 + ∑' j, ‖a j‖ ^ 2) * R) := by
      gcongr
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = _ := by ring

theorem summable_norm_canonicalFactor_sub_one (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (z : ℂ) :
    Summable fun i ↦ ‖canonicalFactor (a i * z) - 1‖ := by
  apply (ha.mul_left (2 * ‖z‖ ^ 2 * Real.exp ((1 + ∑' j, ‖a j‖ ^ 2) * ‖z‖))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)
  exact canonicalFactor_bound_on_ball a ha le_rfl

theorem multipliable_canonicalFactor (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (z : ℂ) :
    Multipliable fun i ↦ canonicalFactor (a i * z) := by
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable
    (summable_norm_canonicalFactor_sub_one a ha z)

theorem hasProdLocallyUniformlyOn_canonicalFactor (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (R : ℝ) :
    HasProdLocallyUniformlyOn (fun i z ↦ canonicalFactor (a i * z)) (canonicalProduct a)
      (Metric.ball 0 R) := by
  have h := (ha.mul_left (2 * R ^ 2 * Real.exp ((1 + ∑' j, ‖a j‖ ^ 2) * R))).hasProdLocallyUniformlyOn_one_add
      (f := fun i z ↦ canonicalFactor (a i * z) - 1)
      (K := Metric.ball (0 : ℂ) R)
      Metric.isOpen_ball
      (Filter.Eventually.of_forall fun i z hz ↦
        canonicalFactor_bound_on_ball a ha (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le) i)
      (fun i ↦ by unfold canonicalFactor; fun_prop)
  simpa only [add_sub_cancel, canonicalProduct] using h

/-- The constructed canonical product is entire, including at its zeros. -/
theorem differentiable_canonicalProduct (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) : Differentiable ℂ (canonicalProduct a) := by
  intro z
  have hp := hasProdLocallyUniformlyOn_canonicalFactor a ha (‖z‖ + 1)
  have hd := hp.differentiableOn
    (Filter.Eventually.of_forall fun t ↦ by
      classical
      apply DifferentiableOn.fun_finset_prod
      intro i _
      unfold canonicalFactor
      fun_prop) Metric.isOpen_ball
  apply hd.differentiableAt
  apply Metric.isOpen_ball.mem_nhds
  simp

theorem canonicalProduct_zero (a : I → ℂ) : canonicalProduct a 0 = 1 := by
  simp [canonicalProduct, canonicalFactor]

end SelbergZeta
