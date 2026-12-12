import Drk.Papers.NoFreeParameters.ActualJetHorizontalAudit

noncomputable section
open Drk.FPL KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
  IntrinsicPhaseSuccessor ProducedBoundaryResponse ActualBoundaryScalarReadout
  ActualPhaseResponseLine ActualBoundaryJetDescent ProducedPhaseReconstruction
  ActualJetHorizontalAudit

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (z : ℂ) :
    actualJet s (z • s.direction) = 0 := actualJet_entering_line hs z

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (J : ℂ →ₗ[ℝ] (Fin 3 → ℝ)) :
    ¬ Function.Surjective (fun v : {v : Vec // Horizontal (producedAnchor s) v} =>
      J (actualJet s v)) := postcomposition_horizontal_not_surjective hs J

example {compact : Bool} {Index : Type*} {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    labelFromSection
      ((((gluedProposal compact (Option Index)).successor
        (ActualBoundaryMarker.enrich s)).content none : Section)) ≠ 0 ∧
      ∀ z : ℂ, actualJet s (z • s.direction) = 0 :=
  ⟨produced_marker_label_nonzero hs, actualJet_entering_line hs⟩

#print axioms actualJet_entering_line
#print axioms postcomposition_horizontal_zero
#print axioms postcomposition_horizontal_not_surjective
#print axioms postcomposition_entering_not_injective
#print axioms produced_marker_label
#print axioms produced_marker_label_nonzero
