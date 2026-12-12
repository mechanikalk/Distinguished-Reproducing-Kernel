-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicRadialGaugeAudit

/-! Tests distinguish a cubic diagonal from the same kernel's normalized
section metric and phase. No reproducing measure integral is asserted. -/

noncomputable section
open Drk.FPL Drk.FPL.QuaternionicRadialGaugeAudit Quaternion
open scoped Quaternion

-- Cancellation also allows negative gauges and zero diagonal readings.
example {X : Type*} (K : X → X → ℍ) (x y : X) :
    normalizedOverlap (fun q r => ((-2 : ℝ) * -2) • K q r) x y =
      normalizedOverlap K x y :=
  overlap_real_gauge K (fun _ => -2) x y (by norm_num) (by norm_num)

example (q : ℍ) : gaugedKernel q q = (((1 + normSq q) ^ 3 : ℝ) : ℍ) := diagonal q

-- The real mixed metric coefficient is one; it is not made three by the gauge.
example : HasDerivAt (fun s : ℝ =>
    deriv (fun t : ℝ => gaugedKernel (s • (1 : ℍ)) (t • (1 : ℍ))) 0) 1 0 := by
  simpa using mixed_jet (1 : ℍ) 1

-- The same imaginary response distinguishes phase coefficients one and three.
example :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      gaugedKernel (s • (1 : ℍ)) (t • QuaternionicGeneratorContraction.iUnit)) 0)
      (-QuaternionicGeneratorContraction.iUnit) 0 ∧
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      QuaternionicCubicPositivity.powerKernel 3 (s • (1 : ℍ))
        (t • QuaternionicGeneratorContraction.iUnit)) 0)
      ((-3 : ℝ) • QuaternionicGeneratorContraction.iUnit) 0 := by
  have hi : star QuaternionicGeneratorContraction.iUnit =
      -QuaternionicGeneratorContraction.iUnit := by
    apply Quaternion.ext <;> norm_num [QuaternionicGeneratorContraction.iUnit]
  constructor
  · simpa [hi] using mixed_jet (1 : ℍ) QuaternionicGeneratorContraction.iUnit
  · simpa [hi] using cubic_mixed_jet (1 : ℍ) QuaternionicGeneratorContraction.iUnit

-- The maintained scalar compact kernel on the same one-coordinate slice.
example (z w : ℂ) :
    QuaternionicCubicPositivity.powerKernel 3
      (QuaternionicPhaseEmbedding.complexScalar z)
      (QuaternionicPhaseEmbedding.complexScalar w) =
    QuaternionicPhaseEmbedding.complexScalar
      (KernelJetCarrier.kernel true 3 (![z, 0] : Fin 2 → ℂ) ![w, 0]) :=
  cubic_complex_slice z w

-- Direct comparison with the existing canonical two-probe calculation.
example :
    normalizedOverlap gaugedKernel (⟨0, 1 / 2, 0, 0⟩ : ℍ) ⟨1 / 2, 0, 0, 0⟩ ≠
    CanonicalKernelPairMetric.kernelAngle (KernelJetCarrier.kernel true 3)
      CanonicalKernelPairMetric.inputProbe CanonicalKernelPairMetric.realProbe := by
  rw [interior_overlap_defect.1, (CanonicalKernelPairMetric.compact_pair 3).1]
  norm_num

-- A zero direction has zero mixed response for both expressions.
example (v : ℍ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => gaugedKernel (s • (0 : ℍ)) (t • v)) 0)
      0 0 ∧
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      QuaternionicCubicPositivity.powerKernel 3 (s • (0 : ℍ)) (t • v)) 0) 0 0 := by
  constructor
  · simpa using mixed_jet 0 v
  · simpa using cubic_mixed_jet 0 v

#print axioms overlap_real_gauge
#print axioms radial_pos
#print axioms tautological_diagonal
#print axioms diagonal
#print axioms overlap_eq_tautological
#print axioms overlap_formula
#print axioms cubic_overlap
#print axioms cubic_complex_slice
#print axioms scaled_formula
#print axioms first_label_derivative
#print axioms mixed_jet
#print axioms cubic_mixed_jet
#print axioms interior_overlap_defect
