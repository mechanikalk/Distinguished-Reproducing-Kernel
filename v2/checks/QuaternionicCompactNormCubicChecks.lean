import Drk.Papers.NoFreeParameters.QuaternionicCompactNormCubic

/-! Checks for the specified full compact frame kernel, including infinity.
These do not identify the kernel of an arbitrary quaternionic realization. -/
noncomputable section
open Quaternion MeasureTheory
open Drk.FPL.QuaternionicCompactNormCubic

-- The new point is the last cubic feature slot of the existing carrier.
example (p : Label) :
    (∑ i, feature p i * star (feature none i)) = kernel p none :=
  feature_contraction p none

-- The literal noncommuting quaternion coefficient survives on the affine chart.
example : kernel (some (⟨0,1/2,0,0⟩ : ℍ)) (some (⟨0,0,1/2,0⟩ : ℍ)) =
    (⟨17/16,0,0,-17/64⟩ : ℍ) := by
  ext <;> norm_num [kernel, frameKernel, framePair, frame, Fin.sum_univ_two, Quaternion.normSq_def']

-- Infinity is not discarded or assigned a zero fiber.
example : kernel (some (⟨0,1/2,0,0⟩ : ℍ)) none = (⟨0,1/8,0,0⟩ : ℍ) ∧
    kernel none none = 1 := by
  constructor
  · ext <;> norm_num [infinity_column, Quaternion.normSq_def']
  · exact infinity_diagonal

-- Origin and infinity ALONE form a valid two-point reproducing kernel.
-- The half-marker is the additional test that defeats that measure.
example (a b : Fin 2) :
    (∑ i : Fin 2, kernel (![some 0, none] a) (![some 0, none] i) *
      kernel (![some 0, none] i) (![some 0, none] b)) =
      kernel (![some 0, none] a) (![some 0, none] b) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [kernel, frameKernel, framePair, frame, Fin.sum_univ_two, Quaternion.normSq_def']

-- The possible infinity mass contributes1/64, which still leaves a strict defect.
example :
    (kernel (some (⟨1/2,0,0,0⟩ : ℍ)) (some 0) *
      kernel (some 0) (some (⟨1/2,0,0,0⟩ : ℍ)) +
      kernel (some (⟨1/2,0,0,0⟩ : ℍ)) none *
      kernel none (some (⟨1/2,0,0,0⟩ : ℍ))).re = 65/64 ∧
    (kernel (some (⟨1/2,0,0,0⟩ : ℍ)) (some (⟨1/2,0,0,0⟩ : ℍ))).re = 125/64 := by
  norm_num [kernel, frameKernel, framePair, frame, Fin.sum_univ_two, Quaternion.normSq_def']

-- Unit normalization really gives a unit quaternionic frame and identity diagonal.
example (p : Label) : (∑ i, normSq (unitFrame p i)) = 1 ∧ normalizedKernel p p = 1 :=
  ⟨unitFrame_norm p, normalized_diagonal p⟩

-- Negative frame gauges are allowed; their endpoint factors cancel exactly.
example (p q : Label) : gaugeKernel (fun _ => -1) p q = kernel p q := by
  simp [gaugeKernel]

-- The global normalized endpoint uses only its own products and integrability.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → Label)
    (hInt : ∀ p q, Integrable (fun x =>
      normalizedKernel p (label x) * normalizedKernel (label x) q) μ)
    (hrep : ∀ p q, (∫ x, normalizedKernel p (label x) *
      normalizedKernel (label x) q ∂μ) = normalizedKernel p q) : False :=
  no_normalized_reproduction μ label (fun a b => hInt (probe a) (probe b))
    (fun a b => hrep (probe a) (probe b))

#print axioms Drk.FPL.QuaternionicCompactNormCubic.affine_kernel
#print axioms Drk.FPL.QuaternionicCompactNormCubic.infinity_column
#print axioms Drk.FPL.QuaternionicCompactNormCubic.infinity_row
#print axioms Drk.FPL.QuaternionicCompactNormCubic.infinity_diagonal
#print axioms Drk.FPL.QuaternionicCompactNormCubic.feature_contraction
#print axioms Drk.FPL.QuaternionicCompactNormCubic.no_weighted_reproduction
#print axioms Drk.FPL.QuaternionicCompactNormCubic.no_reproducing_measure
#print axioms Drk.FPL.QuaternionicCompactNormCubic.no_gauged_reproduction
#print axioms Drk.FPL.QuaternionicCompactNormCubic.normalized_eq_gauge
#print axioms Drk.FPL.QuaternionicCompactNormCubic.unitFrame_norm
#print axioms Drk.FPL.QuaternionicCompactNormCubic.normalized_diagonal
#print axioms Drk.FPL.QuaternionicCompactNormCubic.no_normalized_reproduction
