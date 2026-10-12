import Drk.Papers.NoFreeParameters.CompactReproductionMeasure

/-! Compact-base finiteness controls. Every conclusion concerns the SAME
measure supplied to the section integrals; no replacement volume is chosen. -/
noncomputable section
open MeasureTheory
open Drk.FPL.CompactReproductionMeasure
open scoped BigOperators

-- Two disjoint sections detect the compact base together; neither detects
-- both points. Their individual integrability suffices for the SAME μ.
example (μ : Measure (Fin 2))
    (hInt : ∀ p : Fin 2, Integrable (fun x : Fin 2 => if p = x then (1 : ℝ) else 0) μ) :
    IsFiniteMeasure μ ∧
      ¬ ∃ p : Fin 2, ∀ x : Fin 2, 0 < (if p = x then (1 : ℝ) else 0) := by
  constructor
  · exact finite_of_detecting_energies μ (fun p x : Fin 2 => if p = x then 1 else 0)
      (fun _ => continuous_of_discreteTopology)
      (fun p x => by dsimp only; split_ifs <;> norm_num)
      (fun x => ⟨x, by simp⟩) hInt
  · rintro ⟨p, hp⟩
    fin_cases p
    · simpa using hp 1
    · simpa using hp 0

-- The witness sum really covers both patches, with lower bound one.
example : ∀ x : Fin 2,
    (1 : ℝ) ≤ ∑ p : Fin 2, if p = x then (1 : ℝ) else 0 := by
  intro x
  fin_cases x <;> norm_num [Fin.sum_univ_two]

-- A nonunit constant detects the base; its given integrability already
-- forces finite total measure, without first installing that instance.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    (μ : Measure X) (hInt : Integrable (fun _ : X => (3 : ℝ)) μ) : IsFiniteMeasure μ := by
  exact finite_of_detecting_energies μ (fun _ : Unit => fun _ : X => (3 : ℝ))
    (fun _ => continuous_const) (fun _ _ => by norm_num)
    (fun _ => ⟨(), by norm_num⟩) (fun _ => hInt)

-- The empty base requires no section index and no artificial nonempty
-- hypothesis. The compact minimum step still produces a positive bound.
example {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [IsEmpty X] (μ : Measure X) : IsFiniteMeasure μ := by
  exact finite_of_detecting_energies μ (fun p : Empty => nomatch p)
    (fun p => nomatch p) (fun p => nomatch p) (fun x => isEmptyElim x)
    (fun p => nomatch p)

-- The full two-dimensional value is detected even though its first real
-- coordinate is zero. No fixed scalar component is used in the theorem.
example (μ : Measure (Fin 2))
    (hInt : ∀ p : Fin 2, Integrable
      (fun x : Fin 2 => ‖if p = x then ((0,1) : ℝ × ℝ) else 0‖ ^ 2) μ) :
    IsFiniteMeasure μ := by
  apply finite_of_kernel_diagonal μ
    (fun p x : Fin 2 => if p = x then ((0,1) : ℝ × ℝ) else 0)
    (fun _ => continuous_of_discreteTopology) _ hInt
  intro x
  simp

-- Integrability and continuity alone do not supply detection. A zero
-- family is integrable under every measure and fails at every base point.
example (μ : Measure Unit) :
    (∀ _ : Unit, Integrable (fun _ : Unit => (0 : ℝ)) μ) ∧
      ¬ (∀ x : Unit, ∃ p : Unit, (0 : ℝ) < (fun _ _ => (0 : ℝ)) p x) := by
  constructor
  · intro _
    exact integrable_zero Unit ℝ μ
  · simp

#print axioms Drk.FPL.CompactReproductionMeasure.finite_detecting_family
#print axioms Drk.FPL.CompactReproductionMeasure.uniform_energy_lower_bound
#print axioms Drk.FPL.CompactReproductionMeasure.finite_of_detecting_energies
#print axioms Drk.FPL.CompactReproductionMeasure.finite_of_section_norms
#print axioms Drk.FPL.CompactReproductionMeasure.finite_of_kernel_diagonal
-- Review setup: SUPPORT | diagnostic examples and axiom reports
