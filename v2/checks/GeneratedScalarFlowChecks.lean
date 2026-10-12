import Drk.Papers.NoFreeParameters.GeneratedScalarFlow

open Drk.FPL GeneratedScalarFlow Filter Topology
open scoped Matrix.Norms.Operator

#print axioms commute_of_flow_identity
#print axioms commute_exp_iff_generator
#print axioms readout_commute_of_actual_presentations
#print axioms generator_commute_of_actual_presentations
#print axioms ambientComplexEquivOfActualPresentations
#print axioms actual_generator_commute_of_fixed_state

/- The concrete implemented seed already separates the old complex scalar
action from the newly generated complex algebra on the FULL tangent carrier.
Commutation alone must not be allowed to identify these two scalar images. -/
private abbrev Quarter : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

example : GlobalReturnSuccessor.sharedReturn 1 ![1, 0] = Quarter := by
  simpa only [star_one] using PhaseSectionCalculation.coordinate_phase_return (1 : ℂ)

example : Quarter * Quarter = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Quarter, Matrix.mul_apply, Fin.sum_univ_two]

example : Commute (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) Quarter := by
  change _ * _ = _ * _
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

example : ¬ ∃ a b : ℝ,
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) = a • 1 + b • Quarter := by
  rintro ⟨a, b, h⟩
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) h
  norm_num [Quarter, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] at hentry

/- The same finite return retains its generator's commutant along the
entire exponential, including the old scalar direction above. -/
example : ∀ᶠ t in 𝓝 (0 : ℝ),
    Commute (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (NormedSpace.exp (t • Quarter)) := by
  apply (commute_exp_iff_generator Quarter _).mpr
  change _ * _ = _ * _
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/- The actual same-state connection uses existing geometric suppliers,
not an independently asserted generator covariance equation. -/
example {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : GlobalReturnSuccessor.State compact Index}
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (hfix : ActualSuccessorCovariance.transportState compact Index U s = s) :
    Commute U (GlobalReturnSuccessor.stateGenerator s) :=
  actual_generator_commute_of_fixed_state U hU hs hfix
