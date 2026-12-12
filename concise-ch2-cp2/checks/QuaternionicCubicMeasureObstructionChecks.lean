-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.QuaternionicCubicMeasureObstruction

/-! Finite reproduction tests for the same positive comparison kernel.
These exclude positive scalar reproducing measures, not all quaternionic
solutions of the full reproductive datum. -/

noncomputable section
open MeasureTheory Quaternion
open Drk.FPL Drk.FPL.QuaternionicCubicMetricAudit
open Drk.FPL.QuaternionicCubicMeasureObstruction

example (q : ℍ) :
    kernel q marker + kernel q (-marker) - 2 = (3 / 2 : ℝ) * normSq q := by
  rw [averaged_section]
  ring

example (a : Fin 3) : normSq (probe a) < 1 := probes_inside a

example : kernel marker marker = (125 / 64 : ℝ) := by
  norm_num [kernel, marker, Quaternion.normSq_def']

-- Concentration at the origin reproduces its own row but fails the same
-- marker's diagonal. This tests the last contradiction used in the proof.
example :
    (∫ _ : Unit, kernel 0 0 * kernel 0 marker ∂Measure.dirac ()) = kernel 0 marker ∧
    (∫ _ : Unit, kernel marker 0 * kernel 0 marker ∂Measure.dirac ()) ≠
      kernel marker marker := by
  norm_num [kernel, marker, Quaternion.normSq_def']

-- No radial density, moment values, or ambient scalar choice is supplied.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ q r : ℍ,
      Integrable (fun x => kernel q (label x) * kernel (label x) r) μ)
    (hrep : ∀ q r : ℍ,
      (∫ x, kernel q (label x) * kernel (label x) r ∂μ) = kernel q r) : False :=
  no_positive_reproducing_measure μ label
    (fun a b => hInt (probe a) (probe b))
    (fun a b => hrep (probe a) (probe b))

-- Positive scalar reproduction itself is consistent for the constant kernel;
-- the calculated radial section is what makes this comparison fail.
example (a b : ℍ) :
    (∫ _ : Unit, (fun _ _ : ℍ => (1 : ℝ)) a 0 *
      (fun _ _ : ℍ => (1 : ℝ)) 0 b ∂Measure.dirac ()) = 1 := by simp

-- The library interface carries both product integrability and exact return.
example [MeasurableSpace ℍ] (μ : Measure ℍ)
    (h : Drk.DRK.FixedMeasure.ReproducesWith μ (fun q r => (kernel q r : ℂ))) : False :=
  not_fixed_measure_reproduces μ h

#print axioms kernel_zero_left
#print axioms kernel_zero_right
#print axioms averaged_section
#print axioms probes_inside
#print axioms no_positive_reproducing_measure

#print axioms not_fixed_measure_reproduces
