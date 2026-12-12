import Drk.Papers.NoFreeParameters.QuaternionicValuedMeasureObstruction

/-! The tests retain quaternionic products under the integral. In particular,
taking real parts of the factors separately is explicitly shown to be wrong.
The contradiction concerns this same point-evaluation sampling law only. -/

noncomputable section
open Quaternion MeasureTheory Drk.FPL
open QuaternionicValuedMeasureObstruction
open QuaternionicCubicMeasureObstruction (marker probe)

private def imagMarker : ℍ := ⟨0, 1 / 2, 0, 0⟩

private theorem marker_values :
    kernel marker imagMarker = (⟨19 / 16, -49 / 64, 0, 0⟩ : ℍ) ∧
    kernel imagMarker marker = (⟨19 / 16, 49 / 64, 0, 0⟩ : ℍ) := by
  constructor <;> apply Quaternion.ext <;>
    simp only [kernel, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe] <;>
    norm_num [marker, imagMarker, Quaternion.normSq_def']

-- This full-valued kernel has a genuinely nonreal scalar at interior labels.
example : (kernel marker imagMarker).imI = -(49 / 64 : ℝ) := by
  rw [marker_values.1]
  norm_num

example (q : ℍ) :
    (kernel q marker).re + (kernel q (-marker)).re - 2 =
      (3 / 2 : ℝ) * normSq q := by
  rw [averaged_section]
  ring

-- A guard against replacing the quaternion-valued reproduction law by
-- reproduction of its real part: even this exact product has a nonzero defect.
example :
    (kernel marker imagMarker * kernel imagMarker marker).re -
      (kernel marker imagMarker).re * (kernel imagMarker marker).re =
        (2401 / 4096 : ℝ) := by
  rw [marker_values.1, marker_values.2]
  norm_num

-- Concentration at zero reproduces the full quaternionic origin row but
-- fails the same marker's diagonal, exactly as used by the obstruction.
example :
    (∫ _ : Unit, kernel 0 0 * kernel 0 marker ∂Measure.dirac ()) = kernel 0 marker ∧
    (∫ _ : Unit, kernel marker 0 * kernel 0 marker ∂Measure.dirac ()) ≠
      kernel marker marker := by
  constructor
  · simp [kernel_zero_left]
  · intro h
    have hh := congrArg (fun q : ℍ => q.re) h
    change (∫ _ : Unit, kernel marker 0 * kernel 0 marker ∂Measure.dirac ()).re =
      (kernel marker marker).re at hh
    simp only [kernel_zero_left, kernel_zero_right, mul_one, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, Quaternion.re_one,
      kernel_real_part] at hh
    norm_num [QuaternionicCubicMetricAudit.kernel, marker, Quaternion.normSq_def'] at hh

-- All-label reproduction specializes to the SAME finite quaternionic products.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (label : X → ℍ)
    (hInt : ∀ q r : ℍ, Integrable (fun x => kernel q (label x) * kernel (label x) r) μ)
    (hrep : ∀ q r : ℍ,
      (∫ x, kernel q (label x) * kernel (label x) r ∂μ) = kernel q r) : False :=
  no_positive_reproducing_measure μ label
    (fun a b => hInt (probe a) (probe b))
    (fun a b => hrep (probe a) (probe b))

-- Quaternion-valued constant reproduction is consistent; the calculated
-- nonnegative radial section is what obstructs this particular alternative.
example : (∫ _ : Unit, (1 : ℍ) * 1 ∂Measure.dirac ()) = 1 := by simp

#print axioms kernel_real_part
#print axioms kernel_zero_left
#print axioms kernel_zero_right
#print axioms averaged_section
#print axioms no_positive_reproducing_measure
