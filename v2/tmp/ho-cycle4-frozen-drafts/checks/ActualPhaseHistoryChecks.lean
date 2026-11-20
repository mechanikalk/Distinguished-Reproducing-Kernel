import Drk.Papers.NoFreeParameters.ActualPhaseHistory

noncomputable section
open Drk.FPL ActualPhaseHistory KernelJetCarrier GlobalReturnSuccessor
open IntrinsicPhaseSuccessor ProducedBoundaryResponse ActualPhaseResponseLine

variable {compact : Bool} {Index : Type*} {s : State compact Index}

-- The actual first phase response is nonzero, while the second direction is
-- constant along the same admitted input family, with arbitrary content retained.
example (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t : ℝ => producedAnchor (phaseCurve compact Index s t))
      (responseVector s) 0 ∧ responseVector s ≠ 0 ∧
    deriv (fun t : ℝ => producedAnchor ((gluedProposal compact Index).successor
      (phaseCurve compact Index s t))) 0 = 0 := by
  refine ⟨response_hasDerivAt hs, ?_, (phase_two_step_direction_derivative hs).deriv⟩
  rw [actual_response_is_vertical hs]
  intro h
  have hc := (actual_contact_response hs).1
  rw [actual_response_is_vertical hs, h] at hc
  simp [contact, overlap] at hc

-- Treating the frozen return as the recursive direction derivative gives a
-- nonzero answer where the actual differentiated two-event answer is zero.
example (hs : GluedAdmitted compact Index s) :
    deriv (fun t : ℝ => producedAnchor ((gluedProposal compact Index).successor
      (phaseCurve compact Index s t))) 0 ≠
        (sharedReturn s.phase s.direction).mulVec (responseVector s) := by
  rw [(phase_two_step_direction_derivative hs).deriv]
  exact Ne.symm (frozen_return_response_nonzero hs)

-- Concrete coordinate control works for both kernel signs, every input phase
-- parameter, and every choice of the retained indexed kernel sections.
example (compact : Bool) (Index : Type*) (labels : Index → Vec) (t : ℝ) :
    producedAnchor ((gluedProposal compact Index).successor
      (phaseCurve compact Index (sectionCandidate compact Index labels) t)) =
        ![-1, 0] := by
  rw [phase_two_step_direction (sectionCandidate_admitted compact Index labels) t]
  ext i
  fin_cases i <;> simp [sectionCandidate]

#print axioms two_step_direction
#print axioms phase_two_step_direction
#print axioms phase_two_step_direction_derivative
#print axioms frozen_return_response
#print axioms frozen_return_response_nonzero
