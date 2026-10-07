import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance

noncomputable section
open Drk.FPL.ActualSuccessorCovariance Drk.FPL.RecursivePhaseWitness
open Drk.FPL.FinitePhaseObstruction Drk.FPL.GlobalReturnSuccessor
open Drk.FPL.IntrinsicPhaseSuccessor

#print axioms companion_unitary_covariance
#print axioms sharedReturn_covariance
#print axioms transportState_admitted
#print axioms glued_successor_covariance
#print axioms glued_action_covariance
#print axioms glued_iterate_covariance
#print axioms transportState_phaseSeed
#print axioms producedAfter_covariant
#print axioms producedAfter_weighted_phase_covariant
#print axioms actual_phase_obstruction_inputs

-- Every actual event carries its derived covariance, on both kernel branches.
example (compact : Bool) (m : ℕ) :
    WeightedPhaseCovariant (0 : Fin 2) (producedAfter compact m) :=
  producedAfter_weighted_phase_covariant compact m

-- A diagonal anchor-fixing symmetry transports the determinant phase of
-- the WHOLE input packet, not only its direction or its kernel label.
example (compact : Bool) (δ : ℂ) :
    transportState compact Unit (!![(1 : ℂ), 0; 0, -1]) (phaseSeed compact δ) =
      phaseSeed compact (-δ) := by
  have h := transportState_phaseSeed compact (!![(1 : ℂ), 0; 0, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]) δ
  simpa [Matrix.det_fin_two] using h

example (compact : Bool) :
    WeightedPhaseCovariant (0 : Fin 2) (producedAfter compact 1) ∧
      phaseWitness (producedAfter compact 1) (-1) 1 ![0, (1 / 2 : ℂ)] ≠ 0 :=
  actual_phase_obstruction_inputs compact
