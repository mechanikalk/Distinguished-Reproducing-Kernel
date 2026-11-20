import Drk.Papers.NoFreeParameters.ProducedPhaseFiberTransport

set_option backward.isDefEq.respectTransparency false
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ProducedPhaseCharacter ProducedPhaseFiberTransport ActualBoundaryMarker
open ActualSuccessorCovariance PhaseSectionCalculation

-- Every exact finite expansion reconstructs the phase from produced content.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (p : GeneratedSectionPresentations.Presentation (enrich s)) :
    finitePhase s p = s.phase := by
  rw [finitePhase_eq_decoded, decodedPhase_eq hs]

-- Different retained contents with the same phase remain in the same
-- produced-readout fiber after the SAME full input transport.
example (compact : Bool) (U : ActualPhaseCharacter.TransportGroup) :
    decodedPhase (transportState compact Unit U
      (phaseAxisCandidate compact Unit 1 (fun _ => (1 / 2 : ℂ)))) =
    decodedPhase (transportState compact Unit U
      (phaseAxisCandidate compact Unit 1 (fun _ => (1 / 3 : ℂ)))) := by
  apply (decodedPhase_fiber_transport_iff U U.property.1
    (phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ)))
    (phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 3 : ℂ)))).mpr
  rw [decodedPhase_eq (phaseAxisCandidate_admitted compact Unit 1
      (by norm_num) (fun _ => (1 / 2 : ℂ))),
    decodedPhase_eq (phaseAxisCandidate_admitted compact Unit 1
      (by norm_num) (fun _ => (1 / 3 : ℂ)))]
  rfl

-- Opposite phases stay distinguishable even after different numbers of
-- reproductive events; this is not just forward preservation of equality.
example (compact : Bool) (U : ActualPhaseCharacter.TransportGroup) (m k : ℕ) :
    decodedPhase (((gluedProposal compact Unit).successor^[m])
      (transportState compact Unit U
        (phaseAxisCandidate compact Unit 1 (fun _ => (1 / 2 : ℂ))))) ≠
    decodedPhase (((gluedProposal compact Unit).successor^[k])
      (transportState compact Unit U
        (phaseAxisCandidate compact Unit (-1) (fun _ => (1 / 2 : ℂ))))) := by
  intro h
  have hh := (decodedPhase_fiber_transported_iterates_iff U U.property.1
    (phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ)))
    (phaseAxisCandidate_admitted compact Unit (-1) (by norm_num) (fun _ => (1 / 2 : ℂ)))
    m k).mp h
  rw [decodedPhase_eq (phaseAxisCandidate_admitted compact Unit 1
      (by norm_num) (fun _ => (1 / 2 : ℂ))),
    decodedPhase_eq (phaseAxisCandidate_admitted compact Unit (-1)
      (by norm_num) (fun _ => (1 / 2 : ℂ)))] at hh
  norm_num [phaseAxisCandidate] at hh

-- Arbitrary allowed expansions at both transported inputs need not be
-- literally the same expansion for the finite fiber law to hold.
example {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (U : ActualPhaseCharacter.TransportGroup)
    (p : GeneratedSectionPresentations.Presentation (enrich s))
    (q : GeneratedSectionPresentations.Presentation (enrich t))
    (pU : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U s)))
    (qU : GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U t)))
    (hphase : finitePhase s p ≠ finitePhase t q) :
    finitePhase (transportState compact Index U s) pU ≠
      finitePhase (transportState compact Index U t) qU := by
  intro h
  exact hphase ((finite_fiber_transport_iff U U.property.1 hs ht p q pU qU).mp h)

#print axioms finitePhase_eq_decoded
#print axioms finitePhase_transport
#print axioms decodedPhase_fiber_transport_iff
#print axioms finite_fiber_transport_iff
#print axioms decodedPhase_fiber_transported_iterates_iff
#print axioms realized_fiber_iff_decoded
#print axioms realized_fiber_transport_iff
