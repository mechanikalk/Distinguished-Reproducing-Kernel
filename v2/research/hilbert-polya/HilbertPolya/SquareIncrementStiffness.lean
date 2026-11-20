import HilbertPolya.CompletedReadoutBridge
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Square coordinates for prescribed classes of stiffness profiles.
The first parameterization ranges exactly over profiles with base at least
two and increments at least one. Its real coordinates are unconstrained,
but its image is a restricted class of stiffness profiles. The second,
exponential-base parameterization covers the entire strict Hardy class.
The inherited spectral statement concerns the finite response endpoints;
no arithmetic function is identified with them here.
-/

noncomputable section
namespace HilbertPolya.SquareIncrementStiffness

open Finset Matrix
open HilbertPolya.ResponseJet
open HilbertPolya.JointKernelCharacteristic
open HilbertPolya.CasimirChannelMetric
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.NativePersistentGram
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.CompletedReadoutBridge

/-- Square-increment coordinates for the class with `s 0 ≥ 2` and every
successive stiffness increment at least one. -/
def unconstrainedStiffness (σ : ℕ → ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) + 2 + ∑ j ∈ range (d + 1), (σ j) ^ 2

@[simp] theorem unconstrainedStiffness_zero (σ : ℕ → ℝ) :
    unconstrainedStiffness σ 0 = 2 + (σ 0) ^ 2 := by
  simp [unconstrainedStiffness]

theorem unconstrainedStiffness_lower_bound (σ : ℕ → ℝ) (d : ℕ) :
    (d : ℝ) + 2 ≤ unconstrainedStiffness σ d := by
  unfold unconstrainedStiffness
  exact le_add_of_nonneg_right (sum_nonneg (fun j _ => sq_nonneg (σ j)))

theorem unconstrainedStiffness_zero_ge_two (σ : ℕ → ℝ) :
    2 ≤ unconstrainedStiffness σ 0 := by
  simpa using unconstrainedStiffness_lower_bound σ 0

theorem unconstrainedStiffness_zero_gt_one (σ : ℕ → ℝ) :
    1 < unconstrainedStiffness σ 0 := by
  have := unconstrainedStiffness_zero_ge_two σ
  linarith

/-- The exact increment is one plus the next square. -/
theorem unconstrainedStiffness_step (σ : ℕ → ℝ) (d : ℕ) :
    unconstrainedStiffness σ (d + 1) - unconstrainedStiffness σ d =
      1 + (σ (d + 1)) ^ 2 := by
  unfold unconstrainedStiffness
  rw [sum_range_succ]
  push_cast
  ring

theorem unconstrainedStiffness_step_ge_one (σ : ℕ → ℝ) (d : ℕ) :
    1 ≤ unconstrainedStiffness σ (d + 1) - unconstrainedStiffness σ d := by
  rw [unconstrainedStiffness_step]
  nlinarith [sq_nonneg (σ (d + 1))]

theorem unconstrainedStiffness_pos (σ : ℕ → ℝ) (d : ℕ) :
    0 < unconstrainedStiffness σ d := by
  exact stiffness_pos _ (unconstrainedStiffness_zero_gt_one σ)
    (unconstrainedStiffness_step_ge_one σ) d

/-- One unit coordinate at the base and zero excess later gives the native
linear profile exactly. -/
theorem unconstrainedStiffness_native (d : ℕ) :
    unconstrainedStiffness (fun i => if i = 0 then 1 else 0) d = (d : ℝ) + 3 := by
  unfold unconstrainedStiffness
  rw [sum_eq_single 0]
  · norm_num [add_assoc]
  · intro j _ hj
    simp [hj]
  · intro h0
    exact False.elim (h0 (mem_range.mpr (Nat.succ_pos d)))

/-- Nonnegative inverse square coordinates; other sign choices produce the
same stiffness profile. -/
def squareCoordinates (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (s 0 - 2)
  | d + 1 => Real.sqrt (s (d + 1) - s d - 1)

/-- Every profile in the stated subclass is recovered by its square roots. -/
theorem unconstrainedStiffness_squareCoordinates (s : ℕ → ℝ)
    (hs0 : 2 ≤ s 0) (hstep : ∀ d, 1 ≤ s (d + 1) - s d) :
    unconstrainedStiffness (squareCoordinates s) = s := by
  funext d
  induction d with
  | zero =>
    rw [unconstrainedStiffness_zero, squareCoordinates,
      Real.sq_sqrt (by linarith : 0 ≤ s 0 - 2)]
    ring
  | succ d ih =>
    have hnext := unconstrainedStiffness_step (squareCoordinates s) d
    rw [ih, squareCoordinates,
      Real.sq_sqrt (by linarith [hstep d] : 0 ≤ s (d + 1) - s d - 1)] at hnext
    linarith

/-- Exact image of the square parameterization. Its coordinates remove
inequality premises only within this explicitly characterized subclass. -/
theorem exists_unconstrainedStiffness_iff (s : ℕ → ℝ) :
    (∃ σ : ℕ → ℝ, unconstrainedStiffness σ = s) ↔
      2 ≤ s 0 ∧ ∀ d, 1 ≤ s (d + 1) - s d := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨unconstrainedStiffness_zero_ge_two σ, unconstrainedStiffness_step_ge_one σ⟩
  · rintro ⟨h0, hstep⟩
    exact ⟨squareCoordinates s, unconstrainedStiffness_squareCoordinates s h0 hstep⟩

/-- Every finite endpoint zero in the square-parameterized class inherits
the complete existing spectral certificate. No restrictions on its real
square coordinates need to be assumed separately. -/
theorem unconstrained_spectral_certificate_of_deformedResponse_zero
    (compact : Bool) (σ : ℕ → ℝ) (N : ℕ) (z : ℂ)
    (hz : deformedResponse (unconstrainedStiffness σ) (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ z.im ≠ 0 ∧ 1 - z = star z ∧
      AdmitsPositiveEnergy (casimir z) ∧
      deformedResponse (unconstrainedStiffness σ) (casimir (1 - z)) (N + 1) = 0 ∧
      deformedResponse (unconstrainedStiffness σ) (casimir (star z)) (N + 1) = 0 ∧
      casimirCycleMatrix z ^ 4 = 1 ∧
      (casimirCycleMatrix z).conjTranspose * casimirCycleMatrix z = 1 ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 ∧
      kernelScaleJet z ≠ 0 ∧
      responseHamiltonian (kernelScaleJet z) = (z.im : ℂ) • kernelScaleJet z :=
  spectral_certificate_of_deformedResponse_zero compact
    (unconstrainedStiffness σ) (unconstrainedStiffness_zero_gt_one σ)
    (unconstrainedStiffness_step_ge_one σ) N z hz

/-- Exponential base plus square increments parameterizes the entire strict
Hardy class, including profiles with base strictly between one and two. -/
def fullHardyStiffness (c : ℝ) (σ : ℕ → ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) + 1 + Real.exp c + ∑ j ∈ range d, (σ j) ^ 2

@[simp] theorem fullHardyStiffness_zero (c : ℝ) (σ : ℕ → ℝ) :
    fullHardyStiffness c σ 0 = 1 + Real.exp c := by
  simp [fullHardyStiffness]

theorem fullHardyStiffness_zero_gt_one (c : ℝ) (σ : ℕ → ℝ) :
    1 < fullHardyStiffness c σ 0 := by
  rw [fullHardyStiffness_zero]
  linarith [Real.exp_pos c]

theorem fullHardyStiffness_step (c : ℝ) (σ : ℕ → ℝ) (d : ℕ) :
    fullHardyStiffness c σ (d + 1) - fullHardyStiffness c σ d = 1 + (σ d) ^ 2 := by
  unfold fullHardyStiffness
  rw [sum_range_succ]
  push_cast
  ring

theorem fullHardyStiffness_step_ge_one (c : ℝ) (σ : ℕ → ℝ) (d : ℕ) :
    1 ≤ fullHardyStiffness c σ (d + 1) - fullHardyStiffness c σ d := by
  rw [fullHardyStiffness_step]
  nlinarith [sq_nonneg (σ d)]

/-- Logarithmic base and nonnegative square roots recover every Hardy
profile, with no loss of those whose base is below two. -/
theorem fullHardyStiffness_recovers (s : ℕ → ℝ)
    (hs0 : 1 < s 0) (hstep : ∀ d, 1 ≤ s (d + 1) - s d) :
    fullHardyStiffness (Real.log (s 0 - 1))
      (fun d => Real.sqrt (s (d + 1) - s d - 1)) = s := by
  funext d
  induction d with
  | zero =>
    rw [fullHardyStiffness_zero, Real.exp_log (by linarith : 0 < s 0 - 1)]
    ring
  | succ d ih =>
    have hnext := fullHardyStiffness_step (Real.log (s 0 - 1))
      (fun j => Real.sqrt (s (j + 1) - s j - 1)) d
    rw [ih, Real.sq_sqrt (by linarith [hstep d] : 0 ≤ s (d + 1) - s d - 1)] at hnext
    linarith

/-- Exact coverage of the full strict Hardy class by unconstrained real
coordinates, not a claim that arbitrary positive profiles have Hardy growth. -/
theorem exists_fullHardyStiffness_iff (s : ℕ → ℝ) :
    (∃ c : ℝ, ∃ σ : ℕ → ℝ, fullHardyStiffness c σ = s) ↔
      1 < s 0 ∧ ∀ d, 1 ≤ s (d + 1) - s d := by
  constructor
  · rintro ⟨c, σ, rfl⟩
    exact ⟨fullHardyStiffness_zero_gt_one c σ, fullHardyStiffness_step_ge_one c σ⟩
  · rintro ⟨h0, hstep⟩
    exact ⟨Real.log (s 0 - 1), (fun d => Real.sqrt (s (d + 1) - s d - 1)),
      fullHardyStiffness_recovers s h0 hstep⟩

/-- Every finite endpoint zero in the full Hardy parameterization has the
critical-line and positive-energy certificate. -/
theorem fullHardy_critical_line_of_deformedResponse_zero
    (c : ℝ) (σ : ℕ → ℝ) (N : ℕ) (z : ℂ)
    (hz : deformedResponse (fullHardyStiffness c σ) (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ z.im ≠ 0 ∧ AdmitsPositiveEnergy (casimir z) := by
  obtain ⟨hr, hi, hpos, _⟩ := critical_line_of_deformedResponse_zero false
    (fullHardyStiffness c σ) (fullHardyStiffness_zero_gt_one c σ)
    (fullHardyStiffness_step_ge_one c σ) N z hz
  exact ⟨hr, hi, hpos⟩

end HilbertPolya.SquareIncrementStiffness
