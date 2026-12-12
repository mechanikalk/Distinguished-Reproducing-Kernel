import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpointMeasure

/-! Actual radial moment obstruction and controls. The finite boundary
measure below satisfies only the tested moments, not full reproduction. -/

noncomputable section
open MeasureTheory Filter Quaternion
open Drk.FPL.QuaternionicHardyEndpoint
open Drk.FPL.QuaternionicHardyEndpointMeasure
open scoped BigOperators Topology

example : parameter 0 = 1 / 2 ∧ parameter 1 = 1 / 3 ∧
    moment (parameter 0) = 148 / 27 := by
  norm_num [parameter, moment]

-- No positive point mass at the origin can reproduce this same endpoint.
-- The normalized mass is not assumed; it is obtained inside the theorem.
example (μ : Measure Unit)
    (hInt : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      Integrable (fun _ : Unit => kernel p 0 * kernel 0 w) μ)
    (hrep : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      (∫ _ : Unit, kernel p 0 * kernel 0 w ∂μ) = kernel p w) : False := by
  apply no_interior_reproducing_measure μ (fun _ => 0) _ hInt hrep
  exact Eventually.of_forall (fun _ => by norm_num)

-- An arbitrary positive measure confined to a smaller closed ball fails.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (r : ℝ) (hr : r < 1) (hball : ∀ᵐ x ∂μ, normSq (label x) ≤ r)
    (hInt : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      Integrable (fun x => kernel p (label x) * kernel (label x) w) μ)
    (hrep : ∀ p w : ℍ, normSq p < 1 → normSq w < 1 →
      (∫ x, kernel p (label x) * kernel (label x) w ∂μ) = kernel p w) : False :=
  no_interior_reproducing_measure μ label
    (hball.mono (fun _ hx => lt_of_le_of_lt hx hr)) hInt hrep

private def boundaryProbe : Fin 8 → ℍ :=
  ![⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩,
    ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩]

-- Boundary sampling survives the first moment constraints. This eight-point
-- control is not claimed to reproduce the entire rational kernel.
example (a : Fin 4) :
    (1 / 8 : ℝ) * ∑ b, normSq (boundaryProbe b) = 1 ∧
    (1 / 8 : ℝ) * ∑ b, normSq (firstSection a (boundaryProbe b)) = 3 := by
  simp only [firstSection_normSq]
  fin_cases a <;>
    norm_num [boundaryProbe, coordinate, Quaternion.normSq_def',
      Fin.sum_univ_succ, Matrix.cons_val_succ]

#print axioms parameter_pos
#print axioms parameter_le_half
#print axioms parameter_tendsto
#print axioms moment_tendsto
#print axioms reproduction_forces_boundary
#print axioms no_interior_reproducing_measure
