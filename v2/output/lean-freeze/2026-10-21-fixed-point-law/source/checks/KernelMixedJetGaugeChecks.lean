import Drk.Papers.NoFreeParameters.KernelMixedJetGauge

/-! Exact evaluations retain metric and phase together, while arbitrary
endpoint gauges cancel. The spatial complex structure is not identified
with the reproductive return Q. -/

noncomputable section
open Drk.FPL KernelJetCarrier KernelMixedJetGauge

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
local instance : ContinuousSMul ℝ ℂ where
  continuous_smul := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd

private abbrev Vec := Fin 1 → ℂ
private def radial : Vec := fun _ => 1
private def angular : Vec := fun _ => Complex.I
private def testGauge (z : Vec) : ℂ := 1 + z 0

private theorem testGauge_derivative (v : Vec) :
    HasDerivAt (fun t : ℝ => testGauge (t • v)) (v 0) 0 := by
  simpa only [testGauge, Pi.smul_apply, Complex.real_smul, one_mul] using
    ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).const_add 1).comp_ofReal (z := (0 : ℝ)))

-- The same kernel-derived form contains a positive radial metric and a
-- nonzero antisymmetric phase, on both faces without changing normalization.
example (compact : Bool) :
    mixedJet (kernel compact 3) radial radial = 3 ∧
    mixedJet (kernel compact 3) radial angular = -3 * Complex.I := by
  constructor <;> rw [actual_mixedJet] <;>
    norm_num [overlap, radial, angular, Fin.sum_univ_one]

-- This gauge changes both amplitude and phase, and need only be nonzero
-- at the base: no global nonvanishing or second gauge derivative is supplied.
example (compact : Bool) :
    mixedJet (weightedKernel testGauge (kernel compact 3)) radial angular =
      -3 * Complex.I := by
  rw [actual_weighted_mixedJet compact 3 testGauge radial angular 1 Complex.I
    (by norm_num [testGauge]) (testGauge_derivative radial) (testGauge_derivative angular)]
  norm_num [overlap, radial, angular, Fin.sum_univ_one]

-- Conjugating the scalar kernel reverses the phase; endpoint gauge freedom
-- cannot conceal that category change.
example (compact : Bool) :
    mixedJet (weightedKernel testGauge (fun z w : Vec => star (kernel compact 3 z w)))
      radial angular = 3 * Complex.I := by
  rw [actual_conjugating_weighted_mixedJet compact 3 testGauge radial angular 1 Complex.I
    (by norm_num [testGauge]) (testGauge_derivative radial) (testGauge_derivative angular)]
  norm_num [overlap, radial, angular, Fin.sum_univ_one]

-- The degree hypothesis in the recovered spatial scalar law is substantive.
example (compact : Bool) (u v : Vec) : mixedJet (kernel compact 0) u v = 0 := by
  rw [actual_mixedJet]
  norm_num

-- The covariance bridge starts with only a real-linear chart equivalence.
example {n : Type*} [Fintype n] [DecidableEq n]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (U : (n → ℂ) ≃ₗ[ℝ] (n → ℂ))
    (hjet : ∀ u v, mixedJet (kernel compact p) (U u) (U v) =
      mixedJet (kernel compact p) u v) (u : n → ℂ) :
    U (Complex.I • u) = Complex.I • U u :=
  complex_smul_of_mixedJet_transport compact p hp U hjet Complex.I u

-- Gauge mixed products are essential: for a constant kernel all of them
-- cancel, even with independent nonzero phase velocities at its two ends.
example : jetRatio 1 Complex.I (-Complex.I) 1 = 0 := by
  norm_num [jetRatio]

#print axioms endpoint_gauge_cancellation
#print axioms mixedJet_conjugate
#print axioms mixedJet_pullback
#print axioms actual_mixedJet
#print axioms actual_weighted_mixedJet
#print axioms actual_conjugating_weighted_mixedJet
#print axioms overlap_of_mixedJet_transport
#print axioms complex_smul_of_mixedJet_transport
