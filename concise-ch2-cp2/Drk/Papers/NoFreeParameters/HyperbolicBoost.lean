import Drk.Papers.NoFreeParameters.ProjectiveKernelTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
An explicit noncompact CH² boost on the SAME homogeneous carrier used by
`ProjectiveKernelTransport`. The boost preserves the indefinite Hermitian
form and carrier determinant. Its affine kernel has nonconstant chart
factors; exact reproduction is proved only with the prescribed section
factors retained. The unweighted scalar kernel changes even at the origin.
These are geometric transport calculations, not an identification with the
implemented DRK quarter successor or a Riemann spectral realization.
-/

noncomputable section
namespace Drk.FPL.HyperbolicBoost

open KernelJetCarrier ProjectiveKernelTransport

/-- A real boost in the first spatial coordinate and distinguished line. -/
-- Review role: SUPPORT | HyperbolicBoost.boost
def boost (t : ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks
    !![(Real.cosh t : ℂ), 0; 0, 1]
    (fun i _ => if i = 0 then (Real.sinh t : ℂ) else 0)
    (fun _ j => if j = 0 then (Real.sinh t : ℂ) else 0)
    (fun _ _ => (Real.cosh t : ℂ))

private theorem hyperbolic_identity (t : ℝ) :
    (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cosh_sq_sub_sinh_sq t

/-- The complete carrier action, before passing to projective coordinates. -/
-- Review role: SUPPORT | HyperbolicBoost.mulVec_coordinates
theorem mulVec_coordinates (t : ℝ) (x : Carrier (Fin 2)) :
    (boost t).mulVec x (Sum.inl 0) =
        (Real.cosh t : ℂ) * x (Sum.inl 0) + (Real.sinh t : ℂ) * x (Sum.inr 0) ∧
    (boost t).mulVec x (Sum.inl 1) = x (Sum.inl 1) ∧
    (boost t).mulVec x (Sum.inr 0) =
        (Real.sinh t : ℂ) * x (Sum.inl 0) + (Real.cosh t : ℂ) * x (Sum.inr 0) := by
  simp [boost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The indefinite carrier pairing is exactly preserved. -/
-- Review role: BRIDGE | HyperbolicBoost.preservesForm
theorem preservesForm (t : ℝ) : PreservesForm false (boost t) := by
  intro x y
  obtain ⟨hx0, hx1, hxl⟩ := mulVec_coordinates t x
  obtain ⟨hy0, hy1, hyl⟩ := mulVec_coordinates t y
  simp only [carrierForm, Bool.false_eq_true, ↓reduceIte, overlap, Fin.sum_univ_two,
    hx0, hx1, hxl, hy0, hy1, hyl, star_add, star_mul, Complex.star_def]
  simp only [map_add, map_mul, Complex.conj_ofReal]
  have h := hyperbolic_identity t
  linear_combination
    (x (Sum.inr 0) * (starRingEnd ℂ) (y (Sum.inr 0)) -
      x (Sum.inl 0) * (starRingEnd ℂ) (y (Sum.inl 0))) * h

/-- The affine line denominator is part of the same homogeneous action. -/
-- Review role: SUPPORT | HyperbolicBoost.denominator_formula
theorem denominator_formula (t : ℝ) (z : Fin 2 → ℂ) :
    denominator (boost t) z = (Real.sinh t : ℂ) * z 0 + (Real.cosh t : ℂ) := by
  simpa [denominator, embed] using (mulVec_coordinates t (embed z)).2.2

/-- The boost in the affine ball chart. -/
-- Review role: SUPPORT | HyperbolicBoost.projective_coordinates
theorem projective_coordinates (t : ℝ) (z : Fin 2 → ℂ) :
    projective (boost t) z 0 =
      ((Real.cosh t : ℂ) * z 0 + (Real.sinh t : ℂ)) /
        ((Real.sinh t : ℂ) * z 0 + (Real.cosh t : ℂ)) ∧
    projective (boost t) z 1 =
      z 1 / ((Real.sinh t : ℂ) * z 0 + (Real.cosh t : ℂ)) := by
  obtain ⟨h0, h1, _⟩ := mulVec_coordinates t (embed z)
  unfold projective
  rw [h0, h1, denominator_formula]
  simp [embed]

/-- The ball's first-coordinate bound alone prevents a chart singularity. -/
-- Review role: BRIDGE | HyperbolicBoost.denominator_ne_zero
theorem denominator_ne_zero (t : ℝ) (z : Fin 2 → ℂ) (hz : ‖z 0‖ < 1) :
    denominator (boost t) z ≠ 0 := by
  have hcs : |Real.sinh t| < Real.cosh t := by
    have h := Real.cosh_sq_sub_sinh_sq t
    have hc := Real.cosh_pos t
    nlinarith [sq_abs (Real.sinh t)]
  intro hzero
  rw [denominator_formula] at hzero
  have hm : (Real.sinh t : ℂ) * z 0 = -(Real.cosh t : ℂ) :=
    eq_neg_of_add_eq_zero_left hzero
  have hn := congrArg norm hm
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos t)] at hn
  have hb : |Real.sinh t| * ‖z 0‖ < Real.cosh t :=
    lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hz.le) hcs
  linarith

/-- Parameters add on the full carrier, not only on the affine chart. -/
-- Review role: SUPPORT | HyperbolicBoost.boost_add
theorem boost_add (t r : ℝ) : boost (t + r) = boost t * boost r := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [boost, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Real.cosh_add, Real.sinh_add] <;> ring

-- Review role: SUPPORT | HyperbolicBoost.boost_zero
theorem boost_zero : boost 0 = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [boost]

/-- Negating the parameter is the two-sided carrier inverse. -/
-- Review role: SUPPORT | HyperbolicBoost.boost_inverse
theorem boost_inverse (t : ℝ) : boost t * boost (-t) = 1 ∧ boost (-t) * boost t = 1 := by
  constructor <;> rw [← boost_add] <;> simp [boost_zero]

/-- The boost preserves the carrier volume itself, not just its norm. -/
-- Review role: BRIDGE | HyperbolicBoost.det_boost
theorem det_boost (t : ℝ) : (boost t).det = 1 := by
  have hr : Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)
      (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) (boost t) =
      !![(Real.cosh t : ℂ), 0, (Real.sinh t : ℂ);
         0, 1, 0; (Real.sinh t : ℂ), 0, (Real.cosh t : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_reindex_self (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3), hr,
    Matrix.det_fin_three]
  simpa [pow_two] using hyperbolic_identity t

/-- Exact kernel contraction with the intrinsic line factors retained. -/
-- Review role: BRIDGE | HyperbolicBoost.kernel_covariance
theorem kernel_covariance (t : ℝ) (z w : Fin 2 → ℂ)
    (hz : denominator (boost t) z ≠ 0) (hw : denominator (boost t) w ≠ 0) :
    sectionMultiplier false 3 (denominator (boost t) z) *
      star (sectionMultiplier false 3 (denominator (boost t) w)) *
      kernel false 3 (projective (boost t) z) (projective (boost t) w) =
        kernel false 3 z w :=
  ProjectiveKernelTransport.kernel_covariance false 3 (boost t) (preservesForm t) z w hz hw

/-- The section multiplier composes with the same boost as the base point. -/
-- Review role: BRIDGE | HyperbolicBoost.pullback_add
theorem pullback_add (t r : ℝ) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ)
    (hz : denominator (boost r) z ≠ 0)
    (htz : denominator (boost t) (projective (boost r) z) ≠ 0) :
    chartPullback false 3 (boost (t + r)) f z =
      chartPullback false 3 (boost r) (chartPullback false 3 (boost t) f) z := by
  rw [boost_add]
  exact chartPullback_mul false 3 (boost t) (boost r) f z hz htz

/-- The origin is always inside the boost chart. -/
-- Review role: SUPPORT | HyperbolicBoost.denominator_origin_ne_zero
theorem denominator_origin_ne_zero (t : ℝ) : denominator (boost t) 0 ≠ 0 := by
  rw [denominator_formula]
  simp only [Pi.zero_apply, mul_zero, zero_add, ne_eq, Complex.ofReal_eq_zero]
  exact ne_of_gt (Real.cosh_pos t)

/-- The unweighted scalar kernel changes at the origin by cosh(t)^6. -/
-- Review role: BRIDGE | HyperbolicBoost.raw_kernel_origin
theorem raw_kernel_origin (t : ℝ) :
    kernel false 3 (projective (boost t) 0) (projective (boost t) 0) =
      (Real.cosh t : ℂ) ^ 6 := by
  rw [kernel_transform false 3 (boost t) (preservesForm t) 0 0
    (denominator_origin_ne_zero t) (denominator_origin_ne_zero t)]
  simp only [chartFactor, denominator_formula, Pi.zero_apply, mul_zero, zero_add,
    Bool.false_eq_true, ↓reduceIte, star_pow, Complex.star_def, Complex.conj_ofReal,
    kernel, overlap_zero_left, sub_zero, one_pow, inv_one, mul_one]
  ring

/-- Every nonidentity boost changes the raw scalar kernel, even at this one point. -/
-- Review role: BRIDGE | HyperbolicBoost.raw_kernel_defect
theorem raw_kernel_defect (t : ℝ) (ht : t ≠ 0) :
    kernel false 3 (projective (boost t) 0) (projective (boost t) 0) ≠
      kernel false 3 (0 : Fin 2 → ℂ) 0 := by
  rw [raw_kernel_origin]
  simp only [kernel, Bool.false_eq_true, ↓reduceIte, overlap_zero_left, sub_zero,
    one_pow, inv_one]
  have hc : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht
  have hp : 1 < Real.cosh t ^ 6 := one_lt_pow₀ hc (by decide)
  intro h
  have hreal : Real.cosh t ^ 6 = 1 := by exact_mod_cast h
  linarith

/-- The vacuum section's exact inverse-boost readout at the origin. This
evaluation is the matrix coefficient only in an RKHS realization with the
corresponding reproducing convention; no spectral interpretation is assumed. -/
-- Review role: BRIDGE | HyperbolicBoost.vacuum_readout
theorem vacuum_readout (t : ℝ) :
    chartPullback false 3 (boost (-t)) (kernelSection false 3 0) 0 =
      ((Real.cosh t : ℂ) ^ 3)⁻¹ := by
  simp only [chartPullback, sectionMultiplier, Bool.false_eq_true, ↓reduceIte,
    denominator_formula, Pi.zero_apply, mul_zero, zero_add, Real.cosh_neg,
    kernelSection, kernel, overlap_zero_right, sub_zero, one_pow, inv_one, mul_one]

/-- Weighted kernel covariance on any points in the first-coordinate disk,
in particular all points of the CH² unit ball. -/
-- Review role: BRIDGE | HyperbolicBoost.kernel_covariance_on_chart
theorem kernel_covariance_on_chart (t : ℝ) (z w : Fin 2 → ℂ)
    (hz : ‖z 0‖ < 1) (hw : ‖w 0‖ < 1) :
    sectionMultiplier false 3 (denominator (boost t) z) *
      star (sectionMultiplier false 3 (denominator (boost t) w)) *
      kernel false 3 (projective (boost t) z) (projective (boost t) w) =
        kernel false 3 z w :=
  kernel_covariance t z w (denominator_ne_zero t z hz) (denominator_ne_zero t w hw)

end Drk.FPL.HyperbolicBoost
