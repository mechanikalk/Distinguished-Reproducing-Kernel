import Drk.Papers.NoFreeParameters.PresentationSymmetrySelection
import Drk.Papers.NoFreeParameters.ActualPresentationNaturality
import Drk.Papers.NoFreeParameters.ProducedPhaseReconstruction
import Drk.Papers.NoFreeParameters.ActualStateTopology

open Drk.FPL Drk.DRK Filter Topology Matrix
open GlobalReturnSuccessor IntrinsicPhaseSuccessor GeneratedSectionPresentations
open ActualPresentationNaturality ActualSuccessorCovariance PhaseSectionCalculation
open PresentationSymmetrySelection
open scoped Drk.FPL.ActualStateTopology

#print axioms dimension_two_of_fixed_noncollinear_response
#print axioms dimension_two_of_actual_presentations
#print axioms dimension_two_of_actual_readout_presentations

/-- Integration regression for both signed kernels: all premises come from
one actual whole-state construction, including the noncollinear successor
calculated from its carried phase. Since this construction already uses Fin 2,
this checks the connection and does not prove arbitrary-dimension necessity. -/
example (compact : Bool) (Index : Type*) (δ : ℂ) (hδ : ‖δ‖ = 1) (r : Index → ℂ) :
    (2 : ℕ) = 2 := by
  let s := phaseAxisCandidate compact Index δ r
  have hs := phaseAxisCandidate_admitted compact Index δ hδ r
  have he : SymmetricCandidateStates.coordinateAnchor (0 : Fin 2) = (![1, 0] : Vec) := by
    ext i
    fin_cases i <;> simp [SymmetricCandidateStates.coordinateAnchor]
  refine dimension_two_of_actual_readout_presentations
    (presentations compact Index) atTop (gluedProposal compact Index)
    (presentations_realize compact Index)
    (s := s)
    (output := (gluedKernel compact Index s, (gluedProposal compact Index).successor s))
    rfl 0 (fun y => y.2.direction)
    (ActualStateTopology.continuous_direction.comp continuous_snd) ?_ ?_
  · intro U hU hdet ha
    rw [he] at ha
    obtain ⟨p⟩ := (presentations compact Index).nonempty s
    refine ⟨p, p, Eventually.of_forall (fun j => ?_)⟩
    exact congrArg (fun y : Kernel × State compact Index => y.2.direction)
      (same_state_values_transport U hU hs
        (phaseAxisCandidate_fixed compact Index U hU hdet ha δ r) p p j)
  · simpa only [he] using ProducedPhaseReconstruction.actual_successor_transverse compact Index hs
