import Drk.Papers.NoFreeParameters.CommutatorSelection
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
Calculate the complete common Euler return of the balanced single-commutator
generator in dimension m+2. Its extra entries are cos(t), whereas the actual
matrix exponential has extra entries one. The determinant defect is a theorem
about this specified return. Identifying it with a DRK action is not asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.DeterminantEulerReturn

open Matrix
open scoped Matrix.Norms.Elementwise

/-- The same two balanced coordinates, with all additional directions retained. -/
-- Review role: SUPPORT | DeterminantEulerReturn.generator
def generator (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.diagonal (Fin.cons Complex.I (Fin.cons (-Complex.I) (fun _ : Fin m => 0)))

-- Review role: SUPPORT | DeterminantEulerReturn.twoTerm
def twoTerm (m : ℕ) (a b : ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  a • 1 + b • generator m

-- Review role: SUPPORT | DeterminantEulerReturn.euler
def euler (m : ℕ) (t : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  twoTerm m (Real.cos t) (Real.sin t)

private theorem twoTerm_diagonal (m : ℕ) (a b : ℂ) :
    twoTerm m a b = Matrix.diagonal
      (Fin.cons (a + b * Complex.I) (Fin.cons (a - b * Complex.I) (fun _ : Fin m => a))) := by
  ext i j
  by_cases hij : i = j
  · subst j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun _ => ?_) i) i <;>
      simp [twoTerm, generator, sub_eq_add_neg]
  · simp [twoTerm, generator, Matrix.diagonal, hij]

/-- The complete determinant retains one factor a for every extra direction. -/
-- Review role: BRIDGE | DeterminantEulerReturn.twoTerm_determinant
theorem twoTerm_determinant (m : ℕ) (a b : ℂ) :
    (twoTerm m a b).det = (a ^ 2 + b ^ 2) * a ^ m := by
  rw [twoTerm_diagonal, Matrix.det_diagonal]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h : (a + b * Complex.I) * (a - b * Complex.I) = a ^ 2 + b ^ 2 := by
    calc
      _ = a ^ 2 - b ^ 2 * Complex.I ^ 2 := by ring
      _ = _ := by simp
  rw [← mul_assoc, h]

/-- Exact Euler determinant in every dimension n=m+2. -/
-- Review role: BRIDGE | DeterminantEulerReturn.euler_determinant
theorem euler_determinant (m : ℕ) (t : ℝ) :
    (euler m t).det = (Real.cos t : ℂ) ^ m := by
  have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [euler, twoTerm_determinant, h, one_mul]

-- Review role: SUPPORT | DeterminantEulerReturn.dimension_two_return
theorem dimension_two_return (t : ℝ) : (euler 0 t).det = 1 := by
  simp [euler_determinant]

-- Review role: SUPPORT | DeterminantEulerReturn.dimension_three_return
theorem dimension_three_return (t : ℝ) : (euler 1 t).det = (Real.cos t : ℂ) := by
  simp [euler_determinant]

-- Review role: SUPPORT | DeterminantEulerReturn.dimension_four_return
theorem dimension_four_return (t : ℝ) : (euler 2 t).det = (Real.cos t : ℂ) ^ 2 :=
  euler_determinant 2 t

/-- At quarter turn every positive number of extra directions gives zero volume. -/
-- Review role: BRIDGE | DeterminantEulerReturn.quarter_return_zero
theorem quarter_return_zero (m : ℕ) :
    (euler (m + 1) (Real.pi / 2)).det = 0 := by
  simp [euler_determinant]

/-- The induced determinant-line action destroys any nonzero representative;
invertibility is not assumed when computing this action. -/
-- Review role: BRIDGE | DeterminantEulerReturn.quarter_volume_defect
theorem quarter_volume_defect (m : ℕ) {Ω : ℂ} (hΩ : Ω ≠ 0) :
    (euler (m + 1) (Real.pi / 2)).det * Ω ≠ Ω := by
  rw [quarter_return_zero, zero_mul]
  exact Ne.symm hΩ

/-- The same calculation applies to an actual top alternating volume of columns. -/
-- Review role: BRIDGE | DeterminantEulerReturn.quarter_columns_defect
theorem quarter_columns_defect (m : ℕ)
    (X : Matrix (Fin ((m + 1) + 2)) (Fin ((m + 1) + 2)) ℂ) (hX : X.det ≠ 0) :
    (euler (m + 1) (Real.pi / 2) * X).det ≠ X.det := by
  rw [Matrix.det_mul]
  exact quarter_volume_defect m hX

/-- Within this computed family, exact return of a nonzero determinant
representative for all times selects exactly the two-dimensional member. -/
-- Review role: ALTERNATIVE | DeterminantEulerReturn.exact_nonzero_volume_return_iff
theorem exact_nonzero_volume_return_iff (m : ℕ) {Ω : ℂ} (hΩ : Ω ≠ 0) :
    (∀ t : ℝ, (euler m t).det * Ω = Ω) ↔ m = 0 := by
  constructor
  · intro h
    cases m with
    | zero => rfl
    | succ m => exact False.elim (quarter_volume_defect m hΩ (h (Real.pi / 2)))
  · rintro rfl t
    rw [dimension_two_return, one_mul]

/-- Fixed vectors whose one commutator gives the calculated balanced generator. -/
-- Review role: SUPPORT | DeterminantEulerReturn.firstVector
def firstVector (m : ℕ) : Fin (m + 2) → ℂ :=
  Fin.cons 1 (Fin.cons 1 (fun _ : Fin m => 0))

-- Review role: SUPPORT | DeterminantEulerReturn.secondVector
def secondVector (m : ℕ) : Fin (m + 2) → ℂ :=
  Fin.cons (-Complex.I / 2) (Fin.cons (Complex.I / 2) (fun _ : Fin m => 0))

private theorem pairBlock_eq_generator (m : ℕ) :
    CommutatorSelection.pairBlock (firstVector m) (secondVector m) = generator m := by
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
      norm_num [CommutatorSelection.pairBlock, firstVector, secondVector,
        generator, Matrix.diagonal] <;>
      first
      | (intro h; have hv := congrArg Fin.val h; norm_num at hv)
      | ring

/-- Trace balance is computed for the complete matrix. -/
-- Review role: SUPPORT | DeterminantEulerReturn.generator_trace
theorem generator_trace (m : ℕ) : (generator m).trace = 0 := by
  simp [generator, Matrix.trace, Fin.sum_univ_succ]

/-- This is the existing single-commutator tangent construction in all n=m+2. -/
-- Review role: BRIDGE | DeterminantEulerReturn.generator_single_commutator
theorem generator_single_commutator (m : ℕ) :
    CommutatorSelection.tangentGenerator (firstVector m) (secondVector m) =
      generator m := by
  rw [CommutatorSelection.tangentGenerator, pairBlock_eq_generator, generator_trace]
  simp

end Drk.FPL.DeterminantEulerReturn
