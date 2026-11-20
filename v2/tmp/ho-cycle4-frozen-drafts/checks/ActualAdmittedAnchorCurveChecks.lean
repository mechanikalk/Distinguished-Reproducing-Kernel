import Drk.Papers.NoFreeParameters.ActualAdmittedAnchorCurve
import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry

noncomputable section
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
  ProducedBoundaryResponse ActualBoundaryPhasePlane ActualAdmittedAnchorCurve
  RecursivePhaseWitness PhaseSectionCalculation ReproductiveSpecificationSymmetry

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- The full specification is satisfied at every member, with all content retained.
example (compact : Bool) (t : ℝ) :
    let x := anchorCurve (phaseSeed compact 1) t
    Specification x (gluedKernel compact Unit x, (gluedProposal compact Unit).successor x) ∧
      x.content = (phaseSeed compact 1).content := by
  dsimp only
  exact ⟨actual_output_satisfies (anchorCurve_admitted (seed_admitted compact) t),
    (anchorCurve_preserves_packet (phaseSeed compact 1) t).2.2.2⟩

-- The exact actual response is -e0 for both signs, rather than a normal-plane vector.
example (compact : Bool) :
    HasDerivAt (fun t : ℝ => producedAnchor (anchorCurve (phaseSeed compact 1) t))
      (![-1, 0] : Vec) 0 ∧ (![-1, 0] : Vec) ∉ actualPlane (phaseSeed compact 1) := by
  have h := admitted_horizontal_response_outside_plane (seed_admitted compact)
  have he : -(phaseSeed compact 1).direction = (![-1, 0] : Vec) := by
    ext i
    fin_cases i <;> rfl
  exact ⟨he ▸ h.2.1, he ▸ h.2.2.2.2⟩

-- The actual whole-state action has exact maintained-kernel return on this family.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    (gluedProposal compact Index).action (anchorCurve s t) =
      some (KernelJetCarrier.kernel compact 3,
        (gluedProposal compact Index).successor (anchorCurve s t)) := by
  have h := Drk.DRK.RecursiveResponse.produced_transition (gluedProposal compact Index)
    (gluedDomain compact Index) (glued_branch compact Index) (anchorCurve_admitted hs t)
  exact h.2.1

#print axioms anchorCurve
#print axioms anchorCurve_preserves_packet
#print axioms anchorCurve_admitted
#print axioms producedAnchor_anchorCurve
#print axioms producedAnchor_anchorCurve_derivative
#print axioms admitted_horizontal_response_outside_plane
