import Drk.Papers.NoFreeParameters.RecursivePhaseWitness

noncomputable section
open Drk.FPL.RecursivePhaseWitness Drk.FPL.FinitePhaseObstruction

#print axioms section_orbit_exact_output
#print axioms actual_orbit_phase
#print axioms phase_curve_ne_actual_orbit
#print axioms producedAfter_one_value
#print axioms one_event_phase_witness
#print axioms eventually_nonzero_phase_witness
#print axioms producedAfter_two
#print axioms producedAfter_four
#print axioms two_event_phase_witness_zero
#print axioms four_event_phase_witness_zero
#print axioms successor_iterate_covariance
#print axioms iterate_weighted_phase_covariance
#print axioms dimension_two_of_eventual_phase_witness

-- The witnesses use the actual sections and two raw evaluations.
example : phaseWitness (producedAfter false 1) (-1) 1 ![0, (1 / 2 : ℂ)] =
    6272 / 3375 := by
  exact one_event_phase_witness false

example : phaseWitness (producedAfter true 1) (-1) 1 ![0, (1 / 2 : ℂ)] =
    49 / 32 := by
  exact one_event_phase_witness true

-- The SAME history can lose this particular witness without losing its kernel.
example (compact : Bool) (z : Fin 2 → ℂ) :
    phaseWitness (producedAfter compact 2) (-1) 1 z = 0 := by
  exact two_event_phase_witness_zero compact (by norm_num) (by norm_num) z

example (compact : Bool) (z : Fin 2 → ℂ) :
    phaseWitness (producedAfter compact 4) (-1) 1 z = 0 := by
  exact four_event_phase_witness_zero compact (by norm_num) (by norm_num) z
