import Drk.Papers.NoFreeParameters.CompactEvaluationUniformBound

/-! The bound uses the original evaluation operators and source norm.
Energy continuity is weaker than continuity of the evaluation family. -/
noncomputable section
open Drk.FPL.CompactEvaluationUniformBound

-- An arbitrary, possibly discontinuous sign choice leaves every actual
-- energy constant. No continuity of the sign or of E itself is assumed.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] (sign : X → Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖if sign x then -(ContinuousLinearMap.id ℝ ℝ) else ContinuousLinearMap.id ℝ ℝ‖ ≤ C := by
  apply uniform_operator_bound
    (fun x => if sign x then -(ContinuousLinearMap.id ℝ ℝ) else ContinuousLinearMap.id ℝ ℝ)
  intro u
  have h : (fun x => ‖(if sign x then -(ContinuousLinearMap.id ℝ ℝ)
      else ContinuousLinearMap.id ℝ ℝ) u‖ ^ 2) = fun _ : X => ‖u‖ ^ 2 := by
    funext x
    cases sign x <;> simp
  rw [h]
  exact continuous_const

-- A fixed continuous linear evaluation between arbitrary real Banach/
-- normed spaces requires neither a finite source nor a finite value basis.
example {X H V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : H →L[ℝ] V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ _ : X, ∀ u, ‖A u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
  exact uniform_energy_bound (fun _ : X => A) (fun _ => continuous_const)

-- The empty compact base is allowed; the resulting bound is still
-- nonnegative, without choosing any base point to establish that sign.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] [IsEmpty X]
    (E : X → ℝ →L[ℝ] ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖E x‖ ≤ C := by
  apply uniform_operator_bound E
  intro u
  have h : (fun x => ‖E x u‖ ^ 2) = fun _ : X => (0 : ℝ) := by
    funext x
    exact isEmptyElim x
  rw [h]
  exact continuous_const

-- Compactness matters. On the discrete noncompact base ℕ, all section
-- energies are continuous, but the scalar evaluations n·I are unbounded.
example :
    (∀ u : ℝ, Continuous (fun n : ℕ =>
      ‖((n : ℝ) • ContinuousLinearMap.id ℝ ℝ) u‖ ^ 2)) ∧
    ¬ ∃ C : ℝ, ∀ n : ℕ, ‖(n : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ C := by
  constructor
  · intro _
    exact continuous_of_discreteTopology
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h := ((n : ℝ) • ContinuousLinearMap.id ℝ ℝ).le_opNorm (1 : ℝ)
    have hnorm : (n : ℝ) ≤ ‖(n : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ := by
      simpa using h
    exact (not_le_of_gt hn) (hnorm.trans (hC n))

#print axioms Drk.FPL.CompactEvaluationUniformBound.norm_continuous_of_energy
#print axioms Drk.FPL.CompactEvaluationUniformBound.uniform_operator_bound
#print axioms Drk.FPL.CompactEvaluationUniformBound.uniform_energy_bound
-- Review setup: SUPPORT | diagnostic examples and axiom reports
