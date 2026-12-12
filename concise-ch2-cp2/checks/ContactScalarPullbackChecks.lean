import Drk.Papers.NoFreeParameters.ContactScalarPullback

noncomputable section
open Matrix Drk.FPL.PrimitiveGeneratorContraction Drk.FPL.ContactScalarPullback

private def verticalLift : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearMap.pi fun _ => LinearMap.id

private def area : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  Matrix.toBilin' (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

private def beta : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
  area.compr₂ verticalLift

private def ell : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

private def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

-- A nonzero source area pairing supplies the candidate's nonzero response.
example : contraction beta (bracketOperator beta ell) ≠ 0 := by
  apply contraction_nonzero_of_pullback area beta ell LinearMap.id
  · intro x y
    rfl
  · refine ⟨![1, 0], ![0, 1], ?_⟩
    norm_num [area, Matrix.toBilin'_apply, dotProduct, Fin.sum_univ_two]

-- Covering contact transport derives fixedness, without an assumed equation
-- for the candidate bracket operator or its vertical contraction.
example : (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    (contraction beta (bracketOperator beta ell)) =
    contraction beta (bracketOperator beta ell) := by
  apply contraction_fixed_of_pullback area beta ell LinearMap.id rotation.toLin'
    rotation LinearMap.id
  · intro x y
    rfl
  · exact Function.surjective_id
  · intro x
    rfl
  · intro x y
    simp [area, rotation, Matrix.toBilin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x y
    ext i
    fin_cases i
    simp [beta, area, verticalLift, rotation, Matrix.toBilin'_apply,
      dotProduct, Fin.sum_univ_two]
    ring

private def axis : ℝ →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun i => if i = 0 then LinearMap.id else 0

private def reflection : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

-- A slice with zero pulled-back form has valid lifts and scalar invariance
-- on its image, while it misses the transverse scalar form entirely.
example (x y : ℝ) :
    ell (beta (reflection.mulVec (axis x)) (reflection.mulVec (axis y))) =
      ell (beta (axis x) (axis y)) := by
  apply scalar_preserved_on_image (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    beta ell axis LinearMap.id reflection
  · intro x y
    simp [beta, area, verticalLift, ell, axis,
      Matrix.toBilin'_apply, Fin.sum_univ_two]
  · intro x
    ext i
    fin_cases i <;> simp [reflection, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x y
    rfl

-- Without coverage the same on-image calculation cannot be promoted to
-- invariance on all target horizontal pairs, even for an orthogonal target
-- transport. This diagnoses the bridge's
-- coverage premise only; it is not an example of the full reproductive rule.
example : reflection.transpose * reflection = 1 ∧ ¬ (∀ x y : Fin 2 → ℝ,
    ell (beta (reflection.mulVec x) (reflection.mulVec y)) = ell (beta x y)) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflection, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hh := h ![1, 0] ![0, 1]
    norm_num [beta, area, verticalLift, ell, reflection,
      Matrix.toBilin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hh

#print axioms scalar_preserved_on_image
#print axioms scalar_preserved_of_surjective
#print axioms bracketOperator_nonzero_of_pullback
#print axioms contraction_nonzero_of_pullback
#print axioms contraction_fixed_of_pullback
#print axioms no_nonzero_contact_model
