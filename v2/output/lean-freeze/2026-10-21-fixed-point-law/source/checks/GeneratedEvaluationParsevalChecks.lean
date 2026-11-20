import Drk.Papers.NoFreeParameters.GeneratedEvaluationParseval

/-! Closure controls using the same evaluation operators and measure.
No scalar energy identity is obtained by silently changing either one. -/
noncomputable section
open MeasureTheory Set
open Drk.FPL.GeneratedEvaluationParseval

private theorem id_norm_le_one : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 :=
  (ContinuousLinearMap.id ℝ ℝ).opNorm_le_bound (by norm_num) (fun v => by simp)

-- A genuinely proper dense generating SET: the rational labels suffice
-- to recover Parseval at every real label by the closure theorem.
example (u : ℝ) :
    Integrable (fun _ : Unit => ‖u‖ ^ 2) (Measure.dirac ()) ∧
      (∫ _ : Unit, ‖u‖ ^ 2 ∂Measure.dirac ()) = ‖u‖ ^ 2 := by
  apply parseval_on_closure (Measure.dirac ())
    (fun _ : Unit => ContinuousLinearMap.id ℝ ℝ) 1 (by norm_num)
    (fun _ => id_norm_le_one) (range (fun q : ℚ => (q : ℝ)))
  · intro v _
    exact integrable_const _
  · intro v _
    simp
  · exact Rat.denseRange_cast u

-- Arbitrary normed source and value spaces, and an arbitrary dense real
-- submodule: this control introduces no finite-dimensional carrier.
example {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : H →ₗᵢ[ℝ] V) (S : Submodule ℝ H) (hdense : Dense (S : Set H)) (u : H) :
    Integrable (fun _ : Unit => ‖A u‖ ^ 2) (Measure.dirac ()) ∧
      (∫ _ : Unit, ‖A u‖ ^ 2 ∂Measure.dirac ()) = ‖u‖ ^ 2 := by
  refine parseval_of_dense_submodule (Measure.dirac ())
    (fun _ : Unit => A.toContinuousLinearMap) 1 (by norm_num) ?_ S hdense ?_ ?_ u
  · intro _
    exact A.toContinuousLinearMap.opNorm_le_bound (by norm_num)
      (fun v => by simp)
  · intro v _
    exact integrable_const _
  · intro v _
    simp

-- Density is substantive: a zero evaluator reproduces the zero generated
-- subspace but fails at a nonzero vector under the very same point mass.
example :
    (∫ _ : Unit, ‖(0 : ℝ →L[ℝ] ℝ) 0‖ ^ 2 ∂Measure.dirac ()) = ‖(0 : ℝ)‖ ^ 2 ∧
      (∫ _ : Unit, ‖(0 : ℝ →L[ℝ] ℝ) 1‖ ^ 2 ∂Measure.dirac ()) ≠ ‖(1 : ℝ)‖ ^ 2 := by
  norm_num

-- Doubling the SAME sampling measure without changing the evaluator
-- destroys Parseval. Finiteness and boundedness alone do not provide it.
example :
    (∫ _ : Unit, ‖(1 : ℝ)‖ ^ 2 ∂((2 : ENNReal) • Measure.dirac ())) = 2 ∧
      (∫ _ : Unit, ‖(1 : ℝ)‖ ^ 2 ∂((2 : ENNReal) • Measure.dirac ())) ≠ ‖(1 : ℝ)‖ ^ 2 := by
  norm_num

-- Only energies need measurability. An arbitrary sign choice on a
-- probability space need not be measurable as a vector-valued section.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (sign : X → Bool) (u : ℝ) :
    Integrable (fun x => ‖(if sign x then -(ContinuousLinearMap.id ℝ ℝ)
      else ContinuousLinearMap.id ℝ ℝ) u‖ ^ 2) μ ∧
      (∫ x, ‖(if sign x then -(ContinuousLinearMap.id ℝ ℝ)
        else ContinuousLinearMap.id ℝ ℝ) u‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  let E : X → ℝ →L[ℝ] ℝ := fun x =>
    if sign x then -(ContinuousLinearMap.id ℝ ℝ) else ContinuousLinearMap.id ℝ ℝ
  have henergy (v : ℝ) : (fun x => ‖E x v‖ ^ 2) = fun _ : X => ‖v‖ ^ 2 := by
    funext x
    dsimp only [E]
    cases sign x <;> simp
  refine parseval_on_closure μ E 1 (by norm_num) ?_
    (range (fun q : ℚ => (q : ℝ))) ?_ ?_ (Rat.denseRange_cast u)
  · intro x
    dsimp only [E]
    cases sign x <;> simpa using id_norm_le_one
  · intro v _
    rw [henergy]
    exact integrable_const _
  · intro v _
    rw [henergy]
    simp

#print axioms Drk.FPL.GeneratedEvaluationParseval.parseval_on_closure
#print axioms Drk.FPL.GeneratedEvaluationParseval.parseval_of_dense_submodule
-- Review setup: SUPPORT | diagnostic examples and axiom reports
