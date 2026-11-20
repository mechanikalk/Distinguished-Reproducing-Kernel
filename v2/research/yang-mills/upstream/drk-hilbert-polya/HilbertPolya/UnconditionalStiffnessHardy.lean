import HilbertPolya.PositiveStiffnessEnergy
import HilbertPolya.SquareIncrementStiffness
import HilbertPolya.DeformedLeadingStiffness

/-!
Public interface for the two distinct growth-free statements.

Positive stiffness suffices for negative real finite Casimir roots and hence
for critical-line location of nonreal pullback roots. Square increments
parameterize a specified Hardy subclass with no conditions on the generating
real sequence. Neither statement identifies an arithmetic readout with this
recurrence. The exact real-root examples below distinguish positive Jacobi
energy from positive energy for the two-component Casimir response band.
-/

noncomputable section
namespace HilbertPolya.UnconditionalStiffnessHardy

open HilbertPolya.ResponseJet
open HilbertPolya.JointKernelCharacteristic
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.DeformedLeadingStiffness
open HilbertPolya.PositiveStiffnessEnergy
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.DiagonalDirichletBridge
open HilbertPolya.CompletedReadoutBridge
open HilbertPolya.CasimirChannelMetric
open HilbertPolya.ConjugateAntipodalTransfer

/-- For a positive profile, nonrealness replaces the Hardy growth assumptions
in the full finite spectral certificate. The endpoint remains the canonical
deformed response, not an independently chosen arithmetic function. -/
theorem spectral_certificate_of_nonreal_deformedResponse_zero
    (compact : Bool) (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (N : ℕ) (z : ℂ) (hzim : z.im ≠ 0)
    (hz : deformedResponse s (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ z.im ≠ 0 ∧ 1 - z = star z ∧
      AdmitsPositiveEnergy (casimir z) ∧
      deformedResponse s (casimir (1 - z)) (N + 1) = 0 ∧
      deformedResponse s (casimir (star z)) (N + 1) = 0 ∧
      casimirCycleMatrix z ^ 4 = 1 ∧
      (casimirCycleMatrix z).conjTranspose * casimirCycleMatrix z = 1 ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 ∧
      kernelScaleJet z ≠ 0 ∧
      responseHamiltonian (kernelScaleJet z) = (z.im : ℂ) • kernelScaleJet z := by
  obtain ⟨hr, hpos, hbal⟩ :=
    critical_line_of_nonreal_deformedResponse_zero compact s hs N z hzim hz
  obtain ⟨_, hi, href, hreflect, hconj, hjet, heigen⟩ :=
    spectral_zero_on_critical_line
      (deformedResponse_casimir_is_completedReadout s (N + 1)) z hz hpos
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hr
    norm_num at hr
  exact ⟨hr, hi, href, hpos, hreflect, hconj,
    casimirCycleMatrix_fourth_eq_one z hz0 hz1,
    (casimirCycleMatrix_unitary_iff_critical_line z hz0 hz1).mpr hr,
    hbal, hjet, heigen⟩

/-- At an endpoint of a positive profile, the positive band metric exists
exactly when the pullback parameter is nonreal. -/
theorem positive_band_energy_iff_nonreal_at_endpoint
    (s : ℕ → ℝ) (hs : ∀ d, 0 < s d) (N : ℕ) (z : ℂ)
    (hz : deformedResponse s (casimir z) (N + 1) = 0) :
    AdmitsPositiveEnergy (casimir z) ↔ z.im ≠ 0 := by
  constructor
  · intro h
    exact ((positive_energy_iff_critical_line z).mp h).2
  · intro hi
    exact (critical_line_of_nonreal_deformedResponse_zero false s hs N z hi hz).2.1

/-- No Hardy ratio or growth condition is needed for nonreal endpoint roots
of the profile induced by a positive leading sequence. -/
theorem critical_line_of_nonreal_inducedStiffness_zero (compact : Bool)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (N : ℕ) (z : ℂ)
    (hzim : z.im ≠ 0)
    (hz : deformedResponse (inducedStiffness α) (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ AdmitsPositiveEnergy (casimir z) ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 := by
  exact critical_line_of_nonreal_deformedResponse_zero compact
    (inducedStiffness α) (inducedStiffness_pos α hα) N z hzim hz

/-- The same positive-leading construction has negative real finite Casimir
roots, without normalized leading data or growth assumptions. -/
theorem real_negative_of_inducedStiffness_zero
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (N : ℕ) (μ : ℂ)
    (hz : deformedResponse (inducedStiffness α) μ (N + 1) = 0) :
    μ.im = 0 ∧ μ.re < 0 := by
  exact real_negative_of_deformedResponse_zero_of_pos
    (inducedStiffness α) (inducedStiffness_pos α hα) N μ hz

/-- Positive stiffness can have a real root away from the critical line:
the first endpoint at constant stiffness 3/8 has Casimir root -3/4. -/
theorem positive_stiffness_real_offline_roots :
    (∀ d : ℕ, 0 < (fun _ : ℕ => (3 / 8 : ℝ)) d) ∧
      deformedResponse (fun _ => (3 / 8 : ℝ)) (casimir (1 / 4)) 1 = 0 ∧
      deformedResponse (fun _ => (3 / 8 : ℝ)) (casimir (3 / 4)) 1 = 0 ∧
      (1 / 4 : ℂ).re ≠ 1 / 2 ∧ (3 / 4 : ℂ).re ≠ 1 / 2 := by
  norm_num [deformedResponse_one, casimir]

/-- Positive Jacobi stiffness does not by itself provide a positive metric
for the two-component response Hamiltonian at a real pullback root. -/
theorem positive_stiffness_root_without_band_energy :
    deformedResponse (fun _ => (3 / 8 : ℝ)) (casimir (1 / 4)) 1 = 0 ∧
      ¬ AdmitsPositiveEnergy (casimir (1 / 4)) := by
  constructor
  · norm_num [deformedResponse_one, casimir]
  · rw [positive_energy_iff_critical_line]
    norm_num

/-- The zero-frequency threshold can occur with strictly positive stiffness. -/
theorem positive_stiffness_threshold_root :
    (∀ d : ℕ, 0 < (fun _ : ℕ => (1 / 2 : ℝ)) d) ∧
      deformedResponse (fun _ => (1 / 2 : ℝ)) (casimir (1 / 2)) 1 = 0 ∧
      ¬ AdmitsPositiveEnergy (casimir (1 / 2)) := by
  refine ⟨by intro d; norm_num, ?_, threshold_no_positive_energy⟩
  norm_num [deformedResponse_one, casimir]

end HilbertPolya.UnconditionalStiffnessHardy
