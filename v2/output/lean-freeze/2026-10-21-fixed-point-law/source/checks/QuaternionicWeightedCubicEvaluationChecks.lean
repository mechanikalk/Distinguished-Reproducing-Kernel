import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicEvaluation

/-! Full quaternionic evaluation tests for Kmid. Positivity and the compact
cubic diagonal hold together; positive point-evaluation reproduction fails
for this SAME kernel. This is not a full DRK realization. -/

noncomputable section
open Quaternion MeasureTheory
open Drk.FPL QuaternionicWeightedCubicEvaluation QuaternionicGeneratorContraction
open QuaternionicWeightedCubicAudit (kernel)
open QuaternionicCubicMeasureObstruction (marker)

-- The actual adjoint recovers the imaginary coefficient and acts on a
-- second imaginary coefficient; no real-part convolution is substituted.
example : evaluation marker
    ((evaluation (⟨0, 1 / 2, 0, 0⟩ : ℍ)).adjoint jUnit) =
      (⟨0, 0, 17 / 16, -17 / 64⟩ : ℍ) := by
  rw [evaluation_contraction]
  apply Quaternion.ext <;>
    norm_num [kernel, marker, jUnit, Quaternion.normSq_def']

-- The SAME adjoint gives the degree-three compact diagonal on arbitrary
-- quaternionic values, not only on a specified phase plane.
example (v : ℍ) : evaluation marker ((evaluation marker).adjoint v) =
    (125 / 64 : ℝ) • v := by
  rw [evaluation_diagonal]
  congr 1
  norm_num [marker, Quaternion.normSq_def']

-- The old seven-probe negative test for the literal cube is positive here.
-- Both the labels and coefficients are kept fixed during this comparison.
example :
    (∑ i : Fin 7, ∑ j : Fin 7,
      QuaternionicCubicPositivity.coefficient i * QuaternionicCubicPositivity.coefficient j *
        (kernel (QuaternionicCubicPositivity.probe i)
          (QuaternionicCubicPositivity.probe j)).re) = (15 / 4 : ℝ) := by
  norm_num [kernel, QuaternionicCubicPositivity.coefficient, QuaternionicCubicPositivity.probe,
    iUnit, jUnit, kUnit, Fin.sum_univ_succ, Quaternion.normSq_def']

-- The quotient's real rank is calculated from the onto evaluation itself.
example : Module.finrank ℝ (Carrier ⧸ (evaluation marker).ker) = 4 :=
  evaluation_fiber_finrank marker

-- Finite positive Gram contractions and impossibility of positive sampling
-- reproduction are compatible statements about this very same kernel.
example {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (q v : ι → ℍ) (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ a b : Fin 3, Integrable (fun x =>
      kernel (QuaternionicCubicMeasureObstruction.probe a) (label x) *
        kernel (label x) (QuaternionicCubicMeasureObstruction.probe b)) μ) :
    (0 ≤ ∑ i, ∑ j, inner ℝ (v i) (kernel (q i) (q j) * v j)) ∧
    ¬ (∀ a b : Fin 3, (∫ x,
      kernel (QuaternionicCubicMeasureObstruction.probe a) (label x) *
        kernel (label x) (QuaternionicCubicMeasureObstruction.probe b) ∂μ) =
      kernel (QuaternionicCubicMeasureObstruction.probe a)
        (QuaternionicCubicMeasureObstruction.probe b)) := by
  exact ⟨finite_gram_nonnegative q v,
    fun hrep => QuaternionicWeightedCubicAudit.no_positive_reproducing_measure μ label hInt hrep⟩

-- The retained i and j coefficients do not commute, despite positivity.
example :
    kernel ((1 / 2 : ℝ) • iUnit) marker * kernel ((1 / 2 : ℝ) • jUnit) marker -
      kernel ((1 / 2 : ℝ) • jUnit) marker * kernel ((1 / 2 : ℝ) • iUnit) marker =
        (289 / 2048 : ℝ) • kUnit := by
  apply Quaternion.ext <;>
    norm_num [kernel, marker, iUnit, jUnit, kUnit, Quaternion.normSq_def']

#print axioms feature_contraction
#print axioms evaluation_adjoint
#print axioms evaluation_contraction
#print axioms finite_gram_identity
#print axioms finite_gram_nonnegative
#print axioms evaluation_diagonal
#print axioms evaluation_surjective
#print axioms evaluation_fiber_finrank
