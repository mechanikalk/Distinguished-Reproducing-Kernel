import Drk.Papers.NoFreeParameters.QuaternionicSymmetricCubeDualAudit

/-!
A calculated mixed compact isotropy coefficient. The normalized cubic
`sqrt(3) z₀ z₁²` is a two-mode slice of the mixed `Sym¹(A) ⊗ Sym²(B)`
sector in `Sym³(A ⊕ B)`. We apply the actual homogeneous substitution API,
not a postulated scalar kernel. Real recentering mixes these two modes.

Its self coefficient is `(1-2t²)/sqrt(1+t²)^3`; the cubic diagonal gauge
therefore gives `1-2t²`, not the constant origin row 1. The base matrix is
unitary and the whole transformed four-coordinate column has norm one.
This is a local representation calculation. It does not construct the full
twenty-dimensional kernel, prove its reproduction, or classify all value
representations of the datum.
-/

noncomputable section
namespace Drk.FPL.CompactMixedIsotropyAudit

open QuaternionicSymmetricCubeDualAudit
open scoped BigOperators

-- Review role: SUPPORT | CompactMixedIsotropyAudit.scale
def scale (t : ℝ) : ℝ := (Real.sqrt (1 + t ^ 2))⁻¹

/-- Real normalized compact recentering on the two selected modes. -/
-- Review role: SUPPORT | CompactMixedIsotropyAudit.recentring
def recentring (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (scale t : ℂ) • !![1, (t : ℂ); -(t : ℂ), 1]

-- Review role: SUPPORT | CompactMixedIsotropyAudit.rawColumn
def rawColumn (t : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt 3 * t ^ 2, t ^ 3 - 2 * t, 1 - 2 * t ^ 2, Real.sqrt 3 * t]

/-- All four normalized coefficients of the transformed mixed monomial. -/
-- Review role: SUPPORT | CompactMixedIsotropyAudit.mixedColumn
def mixedColumn (t : ℝ) (i : Fin 4) : ℂ := (scale t ^ 3 * rawColumn t i : ℝ)

private theorem sqrt_ne_zero (t : ℝ) : Real.sqrt (1 + t ^ 2) ≠ 0 := by
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  positivity

private theorem scale_square (t : ℝ) : scale t ^ 2 * (1 + t ^ 2) = 1 := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
  exact inv_mul_cancel₀ (by positivity)

-- Review role: MAIN | CompactMixedIsotropyAudit.recentring_unitary
theorem recentring_unitary (t : ℝ) :
    (recentring t).conjTranspose * recentring t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [recentring, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  all_goals nlinarith [scale_square t]

/-- The coefficient vector is obtained from the full polynomial action. -/
-- Review role: MAIN | CompactMixedIsotropyAudit.mixed_substitution
theorem mixed_substitution (t : ℝ) (z : Fin 2 → ℂ) :
    cubicAction (recentring t) ![0, 0, 1, 0] z = cubicPolynomial (mixedColumn t) z := by
  simp [cubicAction, cubicPolynomial, recentring, mixedColumn, rawColumn,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem rawColumn_norm (t : ℝ) :
    (∑ i, rawColumn t i ^ 2) = (1 + t ^ 2) ^ 3 := by
  norm_num [rawColumn, Fin.sum_univ_succ]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The normalization is checked on the same transformed column. -/
-- Review role: MAIN | CompactMixedIsotropyAudit.mixedColumn_norm
theorem mixedColumn_norm (t : ℝ) :
    (∑ i, Complex.normSq (mixedColumn t i)) = 1 := by
  simp only [mixedColumn, Complex.normSq_ofReal, ← pow_two, mul_pow,
    ← Finset.mul_sum, rawColumn_norm]
  have h := congrArg (fun x : ℝ => x ^ 3) (scale_square t)
  simpa [mul_pow, ← pow_mul] using h

-- Review role: MAIN | CompactMixedIsotropyAudit.mixed_coefficient
theorem mixed_coefficient (t : ℝ) :
    mixedColumn t 2 = ((1 - 2 * t ^ 2) / Real.sqrt (1 + t ^ 2) ^ 3 : ℝ) := by
  change ((scale t ^ 3 * (1 - 2 * t ^ 2) : ℝ) : ℂ) = _
  simp only [scale, inv_pow, div_eq_mul_inv]
  rw [mul_comm]

/-- The cubic diagonal gauge does not make this mixed origin coefficient
constant. It retains the contribution of the second isotropy factor. -/
-- Review role: MAIN | CompactMixedIsotropyAudit.gauged_mixed_coefficient
theorem gauged_mixed_coefficient (t : ℝ) :
    (Real.sqrt (1 + t ^ 2) ^ 3 : ℝ) * mixedColumn t 2 = (1 - 2 * t ^ 2 : ℝ) := by
  rw [mixed_coefficient, ← Complex.ofReal_mul]
  congr 1
  field_simp [sqrt_ne_zero t]

/-- The pure highest coefficient of the SAME substitution has the constant
gauged origin value. The mixed-sector discrepancy is therefore observable. -/
-- Review role: DIAGNOSTIC | CompactMixedIsotropyAudit.gauged_pure_coefficient
theorem gauged_pure_coefficient (t : ℝ) :
    (Real.sqrt (1 + t ^ 2) ^ 3 : ℝ) * cubicCoefficient (recentring t) = (1 : ℂ) := by
  rw [cubic_coefficient]
  change (Real.sqrt (1 + t ^ 2) ^ 3 : ℝ) * ((scale t : ℂ) * 1) ^ 3 = 1
  rw [mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  dsimp only [scale]
  field_simp [sqrt_ne_zero t]

-- Review role: DIAGNOSTIC | CompactMixedIsotropyAudit.gauged_origin_nonconstant
theorem gauged_origin_nonconstant (t : ℝ) (ht : t ≠ 0) :
    (Real.sqrt (1 + t ^ 2) ^ 3 : ℝ) * mixedColumn t 2 ≠ (1 : ℂ) := by
  rw [gauged_mixed_coefficient]
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hr
  have : t ^ 2 = 0 := by linarith
  exact ht (eq_zero_of_pow_eq_zero this)

end Drk.FPL.CompactMixedIsotropyAudit
