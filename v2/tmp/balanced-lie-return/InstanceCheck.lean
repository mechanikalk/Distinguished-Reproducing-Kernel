import Drk.Papers.NoFreeParameters.CH2BalancedReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
#synth ContinuousSMul ℝ ℂ
example (c : ℂ) :
    HasDerivAt (fun t : ℝ => (Real.cos t : ℂ) + (Real.sin t : ℂ)*c) c 0 := by
  convert (Real.hasDerivAt_cos 0).ofReal_comp.add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const c) using 1
  norm_num
