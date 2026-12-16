import Drk.Papers.NoFreeParameters.OctonionicWeightedCubicMeasure

/-! Full octonionic sampling remains in the reproduction test. The scalar
origin row does not assume a scalar convolution or an associative algebra. -/

noncomputable section
open MeasureTheory
open Drk.FPL Drk.FPL.OctonionicBoundaryObstruction
open OctonionicWeightedCubicMeasure

example (q : Horizontal) : kernel 0 q = (1, 0) ∧ kernel q 0 = (1, 0) :=
  ⟨kernel_zero_left q, kernel_zero_right q⟩

example : kernel marker marker = (125 / 64, 0) := marker_diagonal

-- Fano direction6 lies outside the quaternionic slice with directions0,1,3.
example : let q : Horizontal := (0, ![0, 0, 0, 0, 0, 0, 1 / 2])
    (kernel q marker).1 + (kernel q (-marker)).1 = 17 / 8 := by
  dsimp
  rw [averaged_section]
  norm_num [normSq, gram, Fin.sum_univ_succ]

example :
    (∫ _ : Unit, octMul (kernel marker 0) (kernel 0 marker) ∂Measure.dirac ()) ≠
      kernel marker marker := by
  rw [integral_dirac, kernel_zero_left, kernel_zero_right, marker_diagonal]
  intro h
  have hr := congrArg (fun q : Horizontal => q.1) h
  norm_num [octMul, gram] at hr

example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Horizontal)
    (hInt : ∀ a b : Fin 3, Integrable (fun x =>
      octMul (kernel (probe a) (label x)) (kernel (label x) (probe b))) μ) :
    ¬ (∀ a b : Fin 3, (∫ x,
      octMul (kernel (probe a) (label x)) (kernel (label x) (probe b)) ∂μ) =
        kernel (probe a) (probe b)) :=
  fun hrep => no_positive_reproducing_measure μ label hInt hrep

example (q r : Quaternion ℝ) :
    kernel (OctonionicCircleContraction.quaternionSlice q)
      (OctonionicCircleContraction.quaternionSlice r) =
    OctonionicCircleContraction.quaternionSlice
      (QuaternionicWeightedCubicAudit.kernel q r) := kernel_quaternionSlice q r

example (a : Fin 3) : normSq (probe a) < 1 := probes_inside a

#print axioms kernel_zero_left
#print axioms kernel_zero_right
#print axioms averaged_section
#print axioms marker_diagonal
#print axioms probes_inside
#print axioms kernel_quaternionSlice
#print axioms no_positive_reproducing_measure
