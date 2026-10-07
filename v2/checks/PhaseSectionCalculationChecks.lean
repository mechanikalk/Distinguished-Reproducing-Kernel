import Drk.Papers.NoFreeParameters.PhaseSectionCalculation

noncomputable section
open Drk.FPL.PhaseSectionCalculation Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.GlobalReturnSuccessor

#print axioms coordinate_phase_return
#print axioms phaseAxisCandidate_admitted
#print axioms phaseAxisCandidate_actual_output
#print axioms phaseAxisCandidate_successor_direction
#print axioms phaseAxisCandidate_successor_content
#print axioms phaseAxisCandidate_successor_value
#print axioms phaseAxisCandidate_successor_spatial_jet
#print axioms phaseAxisCandidate_successor_content_injective

-- The same fixed interior label and evaluation distinguish opposite phases.
-- These are produced section values, not different maintained kernels.
example :
    (((gluedProposal false Unit).successor
      (phaseAxisCandidate false Unit 1 (fun _ => (1 / 2 : ℂ)))).content () : Section)
      ![0, (1 / 2 : ℂ)] = 64 / 125 := by
  rw [phaseAxisCandidate_successor_value]
  norm_num

example :
    (((gluedProposal false Unit).successor
      (phaseAxisCandidate false Unit (-1) (fun _ => (1 / 2 : ℂ)))).content () : Section)
      ![0, (1 / 2 : ℂ)] = 64 / 27 := by
  rw [phaseAxisCandidate_successor_value]
  norm_num

example :
    (((gluedProposal true Unit).successor
      (phaseAxisCandidate true Unit 1 (fun _ => (1 / 2 : ℂ)))).content () : Section)
      ![0, (1 / 2 : ℂ)] = 27 / 64 := by
  rw [phaseAxisCandidate_successor_value]
  norm_num

example :
    (((gluedProposal true Unit).successor
      (phaseAxisCandidate true Unit (-1) (fun _ => (1 / 2 : ℂ)))).content () : Section)
      ![0, (1 / 2 : ℂ)] = 125 / 64 := by
  rw [phaseAxisCandidate_successor_value]
  norm_num

-- Phase sensitivity is detected in an actual retained section for either sign.
example (compact : Bool) (δ η : ℂ) (h : δ ≠ η) :
    (((gluedProposal compact Unit).successor
      (phaseAxisCandidate compact Unit δ (fun _ => (1 / 2 : ℂ)))).content () : Section) ≠
    (((gluedProposal compact Unit).successor
      (phaseAxisCandidate compact Unit η (fun _ => (1 / 2 : ℂ)))).content () : Section) := by
  exact fun heq => h (phaseAxisCandidate_successor_content_injective compact Unit
    (fun _ => (1 / 2 : ℂ)) () (by norm_num) heq)
