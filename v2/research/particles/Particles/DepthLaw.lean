import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-! PDF 9.1 versus 11.1. The exponential identity is exact; its identification
with physical mass is not derived. A positive normalization gives positive
mass even at zero depth, so the zero-depth massless claim needs a new reading. -/
noncomputable section
namespace Particles.DepthLaw

def depth (r : ℝ) : ℝ := 3 * Real.log (Real.cosh (r/2))
def massWeight (r : ℝ) : ℝ := Real.exp (depth r)

theorem exponential_depth (r : ℝ) : massWeight r = Real.cosh (r/2)^3 := by
  unfold massWeight depth
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log (Real.cosh_pos _)]

theorem depth_zero : depth 0 = 0 := by simp [depth]
theorem massWeight_zero : massWeight 0 = 1 := by simp [massWeight, depth_zero]

theorem normalized_mass_positive (m0 r : ℝ) (hm : 0 < m0) :
    0 < m0 * massWeight r := mul_pos hm (Real.exp_pos _)

theorem zero_depth_not_massless (m0 : ℝ) (hm : 0 < m0) :
    m0 * massWeight 0 ≠ 0 := ne_of_gt (normalized_mass_positive m0 0 hm)

end Particles.DepthLaw
