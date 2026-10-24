import Drk.Papers.NoFreeParameters.KernelJetCarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Paper extract: first response of the signed chart kernel in its label slot.
The original response definition and derivative proof are retained verbatim.
-/

noncomputable section
namespace Drk.FPL.KernelMixedResponse

open KernelJetCarrier

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

variable {n : Type*} [Fintype n]

/-- Calculated first response in the second kernel argument. -/
def firstResponse (compact : Bool) (p : ℕ) (z w v : n → ℂ) : ℂ :=
  if compact then
    (p : ℂ) * (1 + overlap z w) ^ (p - 1) * overlap z v
  else
    (p : ℂ) * overlap z v / (1 - overlap z w) ^ (p + 1)

/-- Differentiate the actual kernel at an arbitrary valid label, without
assuming that the label or evaluation point is the origin. -/
-- Review role: BRIDGE | KernelMixedResponse.kernel_label_derivative
theorem kernel_label_derivative (compact : Bool) (m : ℕ) (z w v : n → ℂ)
    (hchart : compact = false → 1 - overlap z w ≠ 0) :
    HasDerivAt (fun t : ℝ => kernel compact (m + 2) z (w + t • v))
      (firstResponse compact (m + 2) z w v) 0 := by
  let q := overlap z w
  let r := overlap z v
  have ht : HasDerivAt (fun t : ℂ => q + t * r) r 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const r).const_add q
  cases compact
  · have hb : 1 - q ≠ 0 := hchart rfl
    have h := ((((hasDerivAt_const (0 : ℂ) 1).sub ht).pow (m + 2)).inv
      (by simpa using pow_ne_zero (m + 2) hb)).comp_ofReal (z := (0 : ℝ))
    convert h using 1
    · ext t
      simp [kernel, q, r, overlap_add_right, overlap_real_smul_right]
    · dsimp [firstResponse, q, r] at *
      simp only [zero_mul, add_zero, zero_sub]
      field_simp [hb]
      simp only [pow_add]
      ring
  · have h := (((hasDerivAt_const (0 : ℂ) 1).add ht).pow (m + 2)).comp_ofReal
      (z := (0 : ℝ))
    convert h using 1
    · ext t
      simp [kernel, q, r, overlap_add_right, overlap_real_smul_right]
    · simp [firstResponse, q, r]

end Drk.FPL.KernelMixedResponse
