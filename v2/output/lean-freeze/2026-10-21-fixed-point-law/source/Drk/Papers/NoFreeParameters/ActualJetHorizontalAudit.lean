import Drk.Papers.NoFreeParameters.ActualBoundaryJetDescent

/-!
The directional boundary jet of the literal produced marker is a scalar
normal readout, not a map covering horizontal tangent directions. It vanishes
on the horizontal distribution, and so does every real-linear postcomposition.
This is compatible with decoding a nonzero section label from its complete
spatial derivatives at the origin: the two readouts have different arguments
and evaluation points. These calculations concern the actual construction;
they do not assert an H/O realization or counterexample to the full datum.
-/

noncomputable section
namespace Drk.FPL.ActualJetHorizontalAudit

open KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
  IntrinsicPhaseSuccessor ProducedBoundaryResponse ActualBoundaryScalarReadout
  ActualPhaseResponseLine ActualBoundaryJetDescent ProducedPhaseReconstruction

variable {compact : Bool} {Index : Type*}

/-- Every complex multiple of the actual entering anchor is horizontal at
the produced point, hence invisible to this directional marker jet. -/
-- Review role: MAIN | ActualJetHorizontalAudit.actualJet_entering_line
theorem actualJet_entering_line {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (z : ℂ) :
    actualJet s (z • s.direction) = 0 := by
  apply (actualJet_zero_iff_horizontal hs _).mpr
  change overlap (z • s.direction) (producedAnchor s) = 0
  have hscale : overlap (z • s.direction) (producedAnchor s) =
      z * overlap s.direction (producedAnchor s) := by
    simp [overlap, Fin.sum_univ_two]
    ring
  rw [hscale, actual_input_horizontal hs, mul_zero]

/-- No real-linear map applied after the scalar jet can recover a horizontal
direction that the jet annihilates. -/
-- Review role: MAIN | ActualJetHorizontalAudit.postcomposition_horizontal_zero
theorem postcomposition_horizontal_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (J : ℂ →ₗ[ℝ] V)
    (v : {v : Vec // Horizontal (producedAnchor s) v}) :
    J (actualJet s v) = 0 := by
  rw [(actualJet_zero_iff_horizontal hs v).mpr v.property, map_zero]

/-- In particular this postcomposition cannot cover any nontrivial candidate
horizontal carrier. The obstruction is an exact zero map, not a dimension count. -/
-- Review role: MAIN | ActualJetHorizontalAudit.postcomposition_horizontal_not_surjective
theorem postcomposition_horizontal_not_surjective {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
    (J : ℂ →ₗ[ℝ] V) :
    ¬ Function.Surjective (fun v : {v : Vec // Horizontal (producedAnchor s) v} =>
      J (actualJet s v)) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨x, hx⟩ := h v
  exact hv (hx.symm.trans (postcomposition_horizontal_zero hs J x))

/-- Parameterizing the entering horizontal complex line still gives the zero
readout, which cannot identify its distinct parameters. -/
-- Review role: DIAGNOSTIC | ActualJetHorizontalAudit.postcomposition_entering_not_injective
theorem postcomposition_entering_not_injective {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (J : ℂ →ₗ[ℝ] V) :
    ¬ Function.Injective (fun z : ℂ => J (actualJet s (z • s.direction))) := by
  intro h
  have heq : J (actualJet s ((0 : ℂ) • s.direction)) =
      J (actualJet s ((1 : ℂ) • s.direction)) := by
    rw [actualJet_entering_line hs, actualJet_entering_line hs]
  exact zero_ne_one (h heq)

/-- The full coordinate derivative decoder is a different operation: it
recovers the actual half-radius label of the literal produced section. -/
-- Review role: BRIDGE | ActualJetHorizontalAudit.produced_marker_label
theorem produced_marker_label (s : State compact Index) :
    labelFromSection
      ((((gluedProposal compact (Option Index)).successor
        (ActualBoundaryMarker.enrich s)).content none : Section)) =
      (1 / 2 : ℂ) • producedAnchor s := by
  rw [ActualBoundaryMarker.produced_content, labelFromSection_kernelSection]

/-- Nonzero reconstructed marker label coexists with zero directional jet
on the entire entering horizontal line. -/
-- Review role: MAIN | ActualJetHorizontalAudit.produced_marker_label_nonzero
theorem produced_marker_label_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    labelFromSection
      ((((gluedProposal compact (Option Index)).successor
        (ActualBoundaryMarker.enrich s)).content none : Section)) ≠ 0 := by
  rw [produced_marker_label]
  apply smul_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0)
  intro h
  have hn := producedAnchor_normSq hs
  rw [h] at hn
  norm_num at hn

end Drk.FPL.ActualJetHorizontalAudit
