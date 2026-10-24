import Drk.Papers.NoFreeParameters.QuaternionicCubicMeasureObstruction
import Mathlib.Analysis.Quaternion

/-! Paper-copy restriction to the norm-cubic identities used by the compact
positive-measure obstruction. Retained declarations and proofs are unchanged. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicWeightedCubicAudit

open Quaternion
open QuaternionicCubicMeasureObstruction (marker)

-- Review role: SUPPORT | QuaternionicWeightedCubicAudit.kernel
def kernel (q r : ℍ) : ℍ :=
  normSq (1 + q * star r) • (1 + q * star r)

-- Review role: SUPPORT | QuaternionicWeightedCubicAudit.kernel_zero_left
theorem kernel_zero_left (q : ℍ) : kernel 0 q = 1 := by simp [kernel]

-- Review role: SUPPORT | QuaternionicWeightedCubicAudit.kernel_zero_right
theorem kernel_zero_right (q : ℍ) : kernel q 0 = 1 := by simp [kernel]

-- Review role: MAIN | QuaternionicWeightedCubicAudit.diagonal
theorem diagonal (q : ℍ) :
    kernel q q = (((1 + normSq q) ^ 3 : ℝ) : ℍ) := by
  have h : (1 : ℍ) + q * star q = ((1 + normSq q : ℝ) : ℍ) := by
    simp [self_mul_star]
  rw [kernel, h]
  simp only [normSq_coe, Quaternion.smul_coe]
  congr 1

/-- The even section has a strictly nonnegative excess over its origin value. -/
-- Review role: MAIN | QuaternionicWeightedCubicAudit.averaged_section
theorem averaged_section (q : ℍ) :
    (kernel q marker).re + (kernel q (-marker)).re =
      2 + (1 / 2 : ℝ) * normSq q + q.re ^ 2 := by
  norm_num [kernel, marker, Quaternion.normSq_def']
  ring

end Drk.FPL.QuaternionicWeightedCubicAudit
