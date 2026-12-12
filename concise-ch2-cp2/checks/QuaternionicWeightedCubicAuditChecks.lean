import Drk.Papers.NoFreeParameters.QuaternionicWeightedCubicAudit

/-! The real mixed metric agrees with degree three, while the imaginary
response differs and the SAME quaternionic kernel fails positive sampling
reproduction. These are component tests, not a full-datum counterexample. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Quaternion MeasureTheory
open Drk.FPL
open QuaternionicWeightedCubicAudit
open QuaternionicCubicMeasureObstruction (marker probe)

example (q : ℍ) : kernel 0 q = 1 ∧ kernel q 0 = 1 :=
  ⟨kernel_zero_left q, kernel_zero_right q⟩

example : kernel marker marker = ((125 / 64 : ℝ) : ℍ) := by
  rw [diagonal]
  norm_num [marker, Quaternion.normSq_def']

example : HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
    kernel (s • (1 : ℍ)) (t • (1 : ℍ))) 0) ((3 : ℝ) : ℍ) 0 := by
  convert mixed_jet (1 : ℍ) (1 : ℍ) using 1
  ext <;> norm_num

example : HasDerivAt (fun t : ℝ => complexSlice kernel (t : ℂ))
    (3 / 2 : ℂ) 0 := complexSlice_real_hasDerivAt

example : HasDerivAt (fun t : ℝ => complexSlice kernel ((t : ℂ) * Complex.I))
    (Complex.I / 2) 0 := complexSlice_imag_hasDerivAt

example : ¬ DifferentiableAt ℂ (complexSlice kernel) 0 :=
  not_differentiableAt_complexSlice

example : HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
    kernel (s • (1 : ℍ)) (t • (⟨0, 1, 0, 0⟩ : ℍ))) 0)
    (⟨0, -1, 0, 0⟩ : ℍ) 0 := by
  convert mixed_jet (1 : ℍ) (⟨0, 1, 0, 0⟩ : ℍ) using 1
  ext <;> norm_num

example :
    kernel marker (⟨0, 1 / 2, 0, 0⟩ : ℍ) = ⟨17 / 16, -17 / 64, 0, 0⟩ ∧
    QuaternionicCubicPositivity.powerKernel 3 marker (⟨0, 1 / 2, 0, 0⟩ : ℍ) =
      ⟨13 / 16, -47 / 64, 0, 0⟩ := by
  constructor <;> ext <;>
    norm_num [kernel, QuaternionicCubicPositivity.powerKernel, marker,
      Quaternion.normSq_def', pow_succ]

example : (kernel (⟨0, 1 / 2, 0, 0⟩ : ℍ) marker).re +
    (kernel (⟨0, 1 / 2, 0, 0⟩ : ℍ) (-marker)).re = (17 / 8 : ℝ) := by
  rw [averaged_section]
  norm_num [Quaternion.normSq_def']

example :
    (∫ _ : Unit, kernel marker 0 * kernel 0 marker ∂Measure.dirac ()) ≠
      kernel marker marker := by
  simp only [integral_dirac, kernel_zero_left, kernel_zero_right, one_mul]
  intro h
  have hr := congrArg (fun q : ℍ => q.re) h
  norm_num [kernel, marker, Quaternion.normSq_def'] at hr

example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ a b : Fin 3, Integrable (fun x =>
      kernel (probe a) (label x) * kernel (label x) (probe b)) μ) :
    ¬ (∀ a b : Fin 3, (∫ x,
      kernel (probe a) (label x) * kernel (label x) (probe b) ∂μ) =
        kernel (probe a) (probe b)) :=
  fun hrep => no_positive_reproducing_measure μ label hInt hrep

example (q r : ℍ) :
    QuaternionicRadialGaugeAudit.normalizedOverlap kernel q r =
      QuaternionicRadialGaugeAudit.normalizedOverlap
        (QuaternionicCubicPositivity.powerKernel 3) q r :=
  normalized_overlap_eq_cubic q r

example :
    QuaternionicRadialGaugeAudit.normalizedOverlap kernel
      (⟨0, 1 / 2, 0, 0⟩ : ℍ) marker = (17 / 25 : ℝ) ^ 3 := by
  rw [normalized_overlap_eq_cubic, QuaternionicRadialGaugeAudit.cubic_overlap,
    QuaternionicRadialGaugeAudit.overlap_formula]
  norm_num [QuaternionicRadialGaugeAudit.radial, marker, Quaternion.normSq_def']

#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_left
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.kernel_zero_right
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.diagonal
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.scaled_formula
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.first_label_derivative
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.mixed_jet
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.averaged_section
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.no_positive_reproducing_measure

#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.normSq_kernel
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.normalized_overlap_eq_cubic
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.weighted_pair_covariance
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.complexSlice_real_hasDerivAt
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.complexSlice_imag_hasDerivAt
#print axioms Drk.FPL.QuaternionicWeightedCubicAudit.not_differentiableAt_complexSlice
