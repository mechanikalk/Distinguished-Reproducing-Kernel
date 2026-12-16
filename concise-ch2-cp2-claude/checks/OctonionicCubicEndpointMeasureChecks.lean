import Drk.Papers.NoFreeParameters.OctonionicCubicEndpointMeasure

/-! The endpoint obstruction uses all eight coordinates. The finite axis
control below tests only first-section moments, not full reproduction. -/
noncomputable section
open MeasureTheory Filter
open Drk.FPL.OctonionicBoundaryObstruction
open Drk.FPL.OctonionicCubicEndpoint
open Drk.FPL.OctonionicCubicEndpointMeasure
open scoped BigOperators

@[local simp] private theorem vec_five {α : Type*} {n : ℕ}
    (x : α) (v : Fin (n + 5) → α) : Matrix.vecCons x v 5 = v 4 := rfl
@[local simp] private theorem vec_six {α : Type*} {n : ℕ}
    (x : α) (v : Fin (n + 6) → α) : Matrix.vecCons x v 6 = v 5 := rfl
@[local simp] private theorem vec_seven {α : Type*} {n : ℕ}
    (x : α) (v : Fin (n + 7) → α) : Matrix.vecCons x v 7 = v 6 := rfl


-- Strict interior support is a special case; the theorem rejects sphere
-- sampling too and does not add a separate normalization premise.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hball : ∀ᵐ x ∂μ, normSq (label x) < 1)
    (hInt : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      Integrable (fun x => octMul (kernel p (label x)) (kernel (label x) w)) μ)
    (hrep : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      (∫ x, octMul (kernel p (label x)) (kernel (label x) w) ∂μ) = kernel p w) : False :=
  no_closed_ball_reproducing_measure μ label
    (hball.mono (fun _ hx => le_of_lt hx)) hInt hrep

-- This includes arbitrary finite mass at the origin, even zero mass.
-- Exact reproduction at the origin itself would force mass one.
example (μ : Measure Unit)
    (hInt : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      Integrable (fun _ : Unit => octMul (kernel p 0) (kernel 0 w)) μ)
    (hrep : ∀ p w : Horizontal, normSq p < 1 → normSq w < 1 →
      (∫ _ : Unit, octMul (kernel p 0) (kernel 0 w) ∂μ) = kernel p w) : False := by
  apply no_closed_ball_reproducing_measure μ (fun _ => 0) _ hInt hrep
  exact Eventually.of_forall (fun _ => by simp [normSq, gram])

-- An eight-axis probability sample has radius moment one, but each of
-- its first-section norm moments is TWO, not the required THREE.
example (a : Fin 8) :
    (1 / 8 : ℝ) * ∑ b, normSq (axis b) = 1 ∧
    (1 / 8 : ℝ) * ∑ b, normSq (firstSection a (axis b)) = 2 := by
  simp only [firstSection_normSq]
  fin_cases a <;>
    norm_num [axis, Drk.FPL.OctonionicCubicEndpoint.one, coordinate, normSq, gram,
      Fin.sum_univ_succ, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

#print axioms radius_moment_of_eight_sections
#print axioms reproduction_forces_radius_moment
#print axioms no_closed_ball_reproducing_measure
