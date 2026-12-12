import Drk.Papers.NoFreeParameters.HyperbolicBoost

noncomputable section
open Drk.FPL.HyperbolicBoost
open Drk.FPL.ProjectiveKernelTransport Drk.FPL.KernelJetCarrier

#print axioms mulVec_coordinates
#print axioms preservesForm
#print axioms denominator_formula
#print axioms projective_coordinates
#print axioms denominator_ne_zero
#print axioms boost_add
#print axioms boost_zero
#print axioms boost_inverse
#print axioms det_boost
#print axioms Drk.FPL.HyperbolicBoost.kernel_covariance
#print axioms pullback_add
#print axioms denominator_origin_ne_zero
#print axioms raw_kernel_origin
#print axioms raw_kernel_defect
#print axioms vacuum_readout
#print axioms kernel_covariance_on_chart

-- A transported boost frame regenerates the same finite action.
example (t r : ℝ) : boost r * boost t * boost (-r) = boost t := by
  rw [← boost_add, ← boost_add]
  congr 1
  ring

-- Two successive evaluations retain the entire section multiplier.
example (t : ℝ) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ)
    (hz : denominator (boost t) z ≠ 0)
    (hnext : denominator (boost t) (projective (boost t) z) ≠ 0) :
    chartPullback false 3 (boost (t + t)) f z =
      chartPullback false 3 (boost t) (chartPullback false 3 (boost t) f) z :=
  pullback_add t t f z hz hnext

-- The constructed boost is not the unweighted scalar-kernel return.
example : kernel false 3 (projective (boost 1) 0) (projective (boost 1) 0) ≠ 1 := by
  simpa [kernel, overlap] using raw_kernel_defect 1 (by norm_num)
