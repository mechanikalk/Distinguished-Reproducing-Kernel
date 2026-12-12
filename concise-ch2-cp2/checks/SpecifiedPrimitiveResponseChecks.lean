import Drk.Papers.NoFreeParameters.SpecifiedPrimitiveResponse

noncomputable section
open Drk.FPL SpecifiedPrimitiveResponse GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ReproductiveSpecificationSymmetry ProducedBoundaryResponse ActualPhaseResponseLine
open ActualBoundaryPhasePlane KernelJetCarrier

#print axioms specified_direction
#print axioms specified_phase_derivative
#print axioms specified_marker
#print axioms specified_marker_jet
#print axioms primitive_response_certificate
#print axioms complexNormal_restrictScalars
#print axioms complexNormal_singleChannel
#print axioms input_anchor_not_in_actualPlane
#print axioms actualPlane_ne_responseLine
#print axioms rotatingState_admitted
#print axioms rotatingState_output
#print axioms rotatingState_derivative
#print axioms rotatingState_velocity_outside_plane
#print axioms rotatingState_recursive_return

-- Whole specification supplies the literal produced section; no section
-- readout identification is added to the premises.
example {compact : Bool} {Index : Type*}
    (F : State compact (Option Index) → Kernel × State compact (Option Index))
    (hF : ∀ s, GluedAdmitted compact (Option Index) s → Specification s (F s))
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    ((F (ActualBoundaryMarker.enrich s)).2.content none : Section) =
      kernelSection compact 3 ((1 / 2 : ℂ) • producedAnchor s) :=
  specified_marker F hF hs

-- The calculated complex normal channel and the primitive real channel
-- coexist. Equating their underlying real carriers would be false.
example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    Exhaustion.SingleChannel (complexNormal s) ∧
      Exhaustion.SingleChannel (responseLine s) ∧
      (complexNormal s).restrictScalars ℝ ≠ responseLine s := by
  refine ⟨complexNormal_singleChannel s, (primitive_response_certificate hs).2.2.1, ?_⟩
  rw [complexNormal_restrictScalars hs]
  exact actualPlane_ne_responseLine hs

-- This is the actual surviving construction on both faces, not an arbitrary
-- ClosureProposal countermodel: the horizontal anchor curve has all future
-- exact kernel returns, despite its output velocity lying outside the normal
-- phase plane. No assertion places that velocity in the primitive layer.
example (compact : Bool) :
    (![1, 0] : Vec) ∉ actualPlane (rotatingState compact 0) ∧
      ∀ t : ℝ, ∀ n : ℕ,
        (gluedProposal compact Unit).action
          (((gluedProposal compact Unit).successor^[n]) (rotatingState compact t)) =
            some (kernel compact 3,
              ((gluedProposal compact Unit).successor^[n + 1]) (rotatingState compact t)) :=
  ⟨rotatingState_velocity_outside_plane compact, rotatingState_recursive_return compact⟩
