import Drk.Papers.NoFreeParameters.RadialSymmetricPowerEnergy

noncomputable section
open Filter Topology Drk.FPL.RadialSymmetricPowerEnergy

-- Degree zero without a radial multiplier is the constant positive control.
example (a : ℝ) : scalarEnergy 0 0 a = 0 := by
  norm_num [scalarEnergy, radial, phase]

-- The known cubic negative coefficient is recovered by actual differentiation.
example : HasDerivAt (energyPrime 3 0) (-192) 0 := by
  convert energyPrime_deriv_zero 3 0 using 1
  norm_num

example : Tendsto (fun a => scalarEnergy 3 0 a / a ^ 2)
    (𝓝[≠] 0) (𝓝 (-96)) := by
  convert energy_ratio_tendsto 3 0 using 1
  norm_num

-- Cubic diagonal at degree four: the radial factor is retained in the test.
example : Tendsto (fun a => scalarEnergy 4 (1 / 2) a / a ^ 2)
    (𝓝[≠] 0) (𝓝 (-168)) := by
  convert energy_ratio_tendsto 4 (1 / 2) using 1
  norm_num

-- Degree one with cubic diagonal has zero second-order coefficient. Its
-- exclusion is instead the separately calculated compact measure obstruction.
example : Tendsto (fun a => scalarEnergy 1 (-1) a / a ^ 2)
    (𝓝[≠] 0) (𝓝 0) := by
  convert energy_ratio_tendsto 1 (-1) using 1
  norm_num

-- Degree zero's corrected noncompact coefficient is positive; it must not
-- be excluded by this particular local test.
example : Tendsto (fun a => scalarEnergy 0 (-3 / 2) a / a ^ 2)
    (𝓝[≠] 0) (𝓝 24) := by
  convert energy_ratio_tendsto 0 (-3 / 2) using 1
  norm_num

example (m : ℕ) (hm : 1 < m) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ scalarEnergy m (((m : ℝ) - 3) / 2) a < 0 :=
  exists_negative_cubic m hm

-- No prespecified radius is needed for arbitrary positive unweighted degree.
example (m : ℕ) (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ scalarEnergy m 0 a < 0 :=
  exists_negative_unweighted m hm

#print axioms phase_deriv
#print axioms phasePrime_deriv_zero
#print axioms radial_deriv
#print axioms radialPrime_deriv_zero
#print axioms scalarEnergy_zero
#print axioms energyPrime_zero
#print axioms scalarEnergy_deriv
#print axioms energyPrime_deriv_zero
#print axioms energy_ratio_tendsto
#print axioms phase_neg_nat
#print axioms exists_negative
#print axioms exists_negative_unweighted
#print axioms exists_negative_cubic
