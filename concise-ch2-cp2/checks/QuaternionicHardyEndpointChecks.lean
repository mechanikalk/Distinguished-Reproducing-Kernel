-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicHardyEndpoint

/-! Literal endpoint orientation, finite differences, and closed-ball bounds.
These examples do not assume or assert an interior reproducing measure. -/

noncomputable section
open Quaternion Filter Drk.FPL Drk.FPL.QuaternionicHardyEndpoint
open QuaternionicGeneratorContraction (iUnit jUnit kUnit)
open scoped Topology BigOperators

-- Noncommuting labels test the actual order 1-star(q)*p.
example : kernel ((1 / 2 : ℝ) • iUnit) ((1 / 2 : ℝ) • jUnit) =
    (⟨256 / 289, 0, 0, 64 / 289⟩ : ℍ) := by
  apply Quaternion.ext <;> norm_num [kernel, iUnit, jUnit, normSq_def']

example (a : Fin 4) : kernel (marker a (1 / 2)) (marker a (1 / 2)) =
    ((64 / 27 : ℝ) : ℍ) := by
  rw [axis_diagonal a (1 / 2) (by norm_num)]
  norm_num

-- A finite difference is not already its first-order limit.
example : normSq (sectionDifference 0 (1 / 2) 1) = 196 ∧
    normSq (firstSection 0 1) = 9 := by
  constructor <;>
    norm_num [sectionDifference, kernel, marker, axis,
      QuaternionicGeneratorContraction.basisVector, firstSection, coordinate, normSq_def']

example : (fun a : Fin 4 => normSq (firstSection a 1)) = ![9, 1, 1, 1] := by
  funext a
  fin_cases a <;> norm_num [firstSection_normSq, coordinate]

-- The nonzero-parameter hypothesis is essential for the cancelled formula.
example : sectionDifference 0 0 1 = 0 ∧ firstSection 0 1 = (⟨3, 0, 0, 0⟩ : ℍ) := by
  constructor
  · simp [sectionDifference]
  · apply Quaternion.ext <;>
      norm_num [firstSection, coordinate, axis, QuaternionicGeneratorContraction.basisVector]

-- The denominator estimate includes the boundary and is sharp at this pair.
example : denominator 0 (1 / 2) 1 = 1 / 4 ∧
    normSq (sectionDifference 0 (1 / 2) 1) ≤ 43264 := by
  constructor
  · norm_num [denominator, coordinate]
  · exact sectionDifference_normSq_le 0 (1 / 2) 1 (by norm_num)
      (by norm_num) (by norm_num)

-- Pointwise convergence also covers boundary samples, as required by the
-- later support theorem; it does not differentiate an integral.
example {ι : Type*} {L : Filter ι} (t : ι → ℝ)
    (ht : Tendsto t L (𝓝 0)) (hne : ∀ᶠ i in L, t i ≠ 0) :
    Tendsto (fun i => normSq (sectionDifference 0 (t i) 1)) L (𝓝 9) := by
  convert sectionDifference_normSq_tendsto 0 (1 : ℍ) t ht hne using 1
  norm_num [firstSection_normSq, coordinate]

example (a : Fin 4) (t : ℝ) : sectionDifference a t 0 = 0 ∧ firstSection a 0 = 0 := by
  fin_cases a <;> simp [sectionDifference, kernel_zero_left, firstSection, coordinate]

#print axioms marker_normSq
#print axioms kernel_zero_left
#print axioms kernel_zero_right
#print axioms kernel_star
#print axioms axis_denominator
#print axioms kernel_axis
#print axioms axis_diagonal
#print axioms firstSection_normSq
#print axioms sum_firstSection_normSq
#print axioms sectionDifference_eq
#print axioms sectionDifference_normSq
#print axioms sectionDifference_tendsto
#print axioms sectionDifference_normSq_tendsto
#print axioms denominator_bounds
#print axioms sectionDifference_normSq_le
