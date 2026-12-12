import Drk.Papers.NoFreeParameters.KernelPhaseGauge

open Drk.FPL.KernelPhaseGauge

-- A real conformal multiplier adds no phase velocity.
example (a x : ℂ) (ha : a ≠ 0) :
    phaseVelocity (2 * a) (3 * a + 2 * x) = phaseVelocity a x := by
  simpa using phaseVelocity_real_multiplier 2 3 a x (by norm_num) ha

-- A phase multiplier has modulus one but changes the measured phase velocity.
example : Complex.normSq (1 : ℂ) = 1 ∧
    phaseVelocity (1 : ℂ) Complex.I ≠ phaseVelocity (1 : ℂ) 0 := by
  norm_num [phaseVelocity]

-- Product differentiation, not merely equality of kernel diagonals, determines the phase.
example (a x : ℂ) (ha : a ≠ 0) :
    phaseVelocity a (Complex.I * a + x) = 1 + phaseVelocity a x := by
  simpa [phaseVelocity] using phaseVelocity_product 1 a Complex.I x (by norm_num) ha

#print axioms phaseVelocity_product
#print axioms phaseVelocity_of_product_curve
#print axioms phaseVelocity_real_multiplier
#print axioms unit_phase_multiplier
