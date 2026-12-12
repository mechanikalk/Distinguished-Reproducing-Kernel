import Drk.Papers.NoFreeParameters.CompactEvaluationFiniteness

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
open Drk.FPL.CompactEvaluationFiniteness

private def μ : Measure Unit := (1/4 : ℝ≥0∞) • Measure.dirac ()
private instance : IsFiniteMeasure μ := by
  constructor
  norm_num [μ]
private def E : Unit → ℝ →L[ℝ] ℝ := fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private theorem actual_integrable (u : ℝ) : Integrable (fun x => ‖E x u‖^2) μ := by
  change Integrable (fun _ : Unit => ‖2*u‖^2) μ
  exact integrable_const _

private theorem actual_parseval (u : ℝ) : (∫ x, ‖E x u‖^2 ∂μ) = ‖u‖^2 := by
  norm_num [μ, E, integral_smul_measure, norm_smul, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, sq_abs]
  ring

private theorem actual_diagonal (x : Unit) (v : ℝ) : E x ((E x).adjoint v) = (4 : ℝ) • v := by
  norm_num [E]
  ring

-- Complete compact endpoint on the same scaled evaluation/measure pair.
-- D-continuity, trace integrability and source rank are not extra inputs.
example : FiniteDimensional ℝ ℝ ∧
    (Module.finrank ℝ ℝ : ℝ) = (Module.finrank ℝ ℝ : ℝ) * ∫ _ : Unit, (4 : ℝ) ∂μ := by
  exact compact_return_finite_and_dimension μ E (fun _ => 4)
    (fun _ => continuous_of_discreteTopology) actual_integrable actual_parseval
    (fun _ => by norm_num) actual_diagonal

-- The diagonal regularity is read back from finite actual energies.
example (D : Unit → ℝ) (h : ∀ x v, E x ((E x).adjoint v) = D x • v) : Continuous D := by
  exact scalar_diagonal_continuous E D (fun _ => continuous_of_discreteTopology) h

-- Returning E=2I under an unscaled Dirac measure violates exact reproduction.
example : ¬ (∀ u : ℝ, (∫ x, ‖E x u‖^2 ∂Measure.dirac ()) = ‖u‖^2) := by
  intro h
  have hh := h 1
  norm_num [E] at hh

-- The inferred rank is an integer: scalar diagonal mass3/2 cannot reproduce
-- a scalar-valued Hilbert carrier. No finite source dimension is assumed.
example {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ν : Measure X) (F : X → H →L[ℝ] ℝ) (D : X → ℝ)
    (hD : Integrable D ν) (hint : ∀ u, Integrable (fun x => ‖F x u‖^2) ν)
    (hparseval : ∀ u, (∫ x, ‖F x u‖^2 ∂ν) = ‖u‖^2)
    (hdiag : ∀ᵐ x ∂ν, ∀ v, F x ((F x).adjoint v) = D x • v)
    (hmass : (∫ x, D x ∂ν) = 3/2) : False := by
  have hd := dimension_eq_of_integrable_diagonal ν F D hD hint hparseval hdiag
  simp only [Module.finrank_self, Nat.cast_one, one_mul, hmass] at hd
  have hl : (1 : ℝ) < (Module.finrank ℝ H : ℝ) := by rw [hd]; norm_num
  have hu : (Module.finrank ℝ H : ℝ) < (2 : ℝ) := by rw [hd]; norm_num
  have hln : 1 < Module.finrank ℝ H := by exact_mod_cast hl
  have hun : Module.finrank ℝ H < 2 := by exact_mod_cast hu
  omega

-- A zero value fiber makes a positive scalar diagonal vacuous. Such an
-- evaluator does not detect the base; Nontrivial V is necessary for the
-- compact measure inference.
example (v : EuclideanSpace ℝ (Fin 0)) :
    (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))
      ((0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)).adjoint v) =
        (1 : ℝ) • v := by
  have hv : v = 0 := Subsingleton.elim _ _
  simp [hv]

#print axioms Drk.FPL.CompactEvaluationFiniteness.finite_of_integrable_diagonal
#print axioms Drk.FPL.CompactEvaluationFiniteness.dimension_eq_of_integrable_diagonal
#print axioms Drk.FPL.CompactEvaluationFiniteness.finite_measure_of_positive_diagonal
#print axioms Drk.FPL.CompactEvaluationFiniteness.scalar_diagonal_continuous
#print axioms Drk.FPL.CompactEvaluationFiniteness.compact_return_finite_and_dimension
