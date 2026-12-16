import Drk.Papers.NoFreeParameters.ReproductiveAdjointCovariance
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
The real radial restriction of the quaternionic section action displayed in
Gimperlein--Goffeng, arXiv:2512.10018v2, Section 7.2 (PDF page 36), following
Liu--Zhang: `|J|⁻² tau_l(J⁻¹)`, where `tau_l(r)=r^l` for positive real r.
The extra norm factor is retained. The computed evaluation diagonal exponent
is `l+2`, not `l`. This calculation does not construct the full representation,
its regularity equation, or its reproducing kernel, and does not identify an
arbitrary H/O candidate with this particular bundle and trivialization.

At squared radius one half a cubic diagonal forces degree one. The interior
discrete-series range `2 ≤ l` remains an explicitly supplied source condition;
the boundary Hardy/Szego endpoint is not excluded by that condition.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicDiscreteSeriesDiagonal

open scoped InnerProductSpace

-- Review role: SUPPORT | QuaternionicDiscreteSeriesDiagonal.radial
def radial (t : ℝ) : ℝ := 1 - t ^ 2

-- Review role: SUPPORT | QuaternionicDiscreteSeriesDiagonal.boost
def boost (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (radial t))⁻¹ • !![1, t; t, 1]

/-- `J(g_t⁻¹,t)` for `g_t = D⁻¹/² [[1,t],[t,1]]`. -/
-- Review role: SUPPORT | QuaternionicDiscreteSeriesDiagonal.cocycle
def cocycle (t : ℝ) : ℝ := boost (-t) 1 0 * t + boost (-t) 1 1

/-- The literal radial restriction of `|J|⁻² tau_l(J⁻¹)`. -/
-- Review role: SUPPORT | QuaternionicDiscreteSeriesDiagonal.bundleWeight
def bundleWeight (l : ℕ) (t : ℝ) : ℝ :=
  (|cocycle t| ^ 2)⁻¹ * ((cocycle t)⁻¹) ^ l

private theorem radial_neg (t : ℝ) : radial (-t) = radial t := by
  simp [radial]

/-- Both factors are the same actual real boost, with opposite parameter. -/
-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.boost_inverse
theorem boost_inverse (t : ℝ) (ht : 0 < radial t) :
    boost t * boost (-t) = 1 ∧ boost (-t) * boost t = 1 := by
  have hs : Real.sqrt (radial t) ^ 2 = 1 - t ^ 2 := by
    simpa [radial] using Real.sq_sqrt (le_of_lt ht)
  have hn : Real.sqrt (radial t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [boost, radial_neg, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> nlinarith [hs]

/-- The fractional linear image of zero is the same real parameter t. -/
-- Review role: BRIDGE | QuaternionicDiscreteSeriesDiagonal.boost_zero
theorem boost_zero (t : ℝ) (ht : 0 < radial t) :
    boost t 0 1 / boost t 1 1 = t := by
  have hn : Real.sqrt (radial t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  simp [boost]
  field_simp

-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.cocycle_eq_sqrt
theorem cocycle_eq_sqrt (t : ℝ) (ht : 0 < radial t) :
    cocycle t = Real.sqrt (radial t) := by
  have hs : Real.sqrt (radial t) ^ 2 = 1 - t ^ 2 := by
    simpa [radial] using Real.sq_sqrt (le_of_lt ht)
  have hn : Real.sqrt (radial t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  simp [cocycle, boost, radial_neg]
  field_simp
  nlinarith [hs]

/-- Squaring the same section multiplier supplies the evaluation diagonal. -/
-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.bundleWeight_sq
theorem bundleWeight_sq (l : ℕ) (t : ℝ) (ht : 0 < radial t) :
    bundleWeight l t ^ 2 = (radial t ^ (l + 2))⁻¹ := by
  have hs := Real.sq_sqrt (le_of_lt ht)
  rw [bundleWeight, cocycle_eq_sqrt t ht, abs_of_nonneg (Real.sqrt_nonneg _), hs]
  have hi : ((Real.sqrt (radial t))⁻¹) ^ 2 = (radial t)⁻¹ := by
    rw [inv_pow, hs]
  calc
    ((radial t)⁻¹ * ((Real.sqrt (radial t))⁻¹) ^ l) ^ 2 =
        ((radial t)⁻¹) ^ 2 * (((Real.sqrt (radial t))⁻¹) ^ 2) ^ l := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm l 2]
    _ = ((radial t)⁻¹) ^ 2 * ((radial t)⁻¹) ^ l := by rw [hi]
    _ = ((radial t)⁻¹) ^ (l + 2) := by rw [pow_add]; ring
    _ = (radial t ^ (l + 2))⁻¹ := by rw [inv_pow]

-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.bundleWeight_sq_half
theorem bundleWeight_sq_half (l : ℕ) :
    bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = (2 : ℝ) ^ (l + 2) := by
  have hr : radial (Real.sqrt (1 / 2)) = 1 / 2 := by
    norm_num [radial, Real.sq_sqrt]
  rw [bundleWeight_sq l _ (by rw [hr]; norm_num), hr, ← inv_pow]
  norm_num

/-- The diagonal exponent is fixed by the literal section multiplier. -/
-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.diagonal_exponent
theorem diagonal_exponent (l p : ℕ)
    (h : bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = (2 : ℝ) ^ p) : p = l + 2 := by
  rw [bundleWeight_sq_half] at h
  exact ((pow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1)) h).symm

/-- This is degree selection within the specified noncompact bundle action,
not selection of an arbitrary field or dimension. -/
-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.degree_one_of_cubic_diagonal
theorem degree_one_of_cubic_diagonal (l : ℕ)
    (h : bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = 8) : l = 1 := by
  have he := diagonal_exponent l 3 (by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using h)
  omega

-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.no_cubic_interior_degree
theorem no_cubic_interior_degree (l : ℕ) (hl : 2 ≤ l)
    (h : bundleWeight l (Real.sqrt (1 / 2)) ^ 2 = 8) : False := by
  have := degree_one_of_cubic_diagonal l h
  omega

/-- Adjointness connects the calculated multiplier to the SAME two evaluation
maps and the SAME isometric section action. Only their stated naturality and
origin coisometry are used; no off-diagonal kernel formula is guessed. -/
-- Review role: MAIN | QuaternionicDiscreteSeriesDiagonal.evaluation_diagonal
theorem evaluation_diagonal {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (l : ℕ) (t : ℝ) (ht : 0 < radial t)
    (E0 Et : H →L[ℝ] V) (U : H ≃ₗᵢ[ℝ] H)
    (htransport : ∀ f, Et (U f) = bundleWeight l t • E0 f)
    (hzero : ∀ v, E0 (E0.adjoint v) = v) (v : V) :
    Et (Et.adjoint v) = (radial t ^ (l + 2))⁻¹ • v := by
  have ha : Et.adjoint v = U (bundleWeight l t • E0.adjoint v) := by
    apply ext_inner_right ℝ
    intro x
    obtain ⟨y, rfl⟩ := U.surjective x
    rw [ContinuousLinearMap.adjoint_inner_left, U.inner_map_map, htransport]
    simp [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
      real_inner_smul_right]
  rw [ha, htransport, map_smul, hzero, smul_smul, ← pow_two,
    bundleWeight_sq l t ht]

end Drk.FPL.QuaternionicDiscreteSeriesDiagonal
