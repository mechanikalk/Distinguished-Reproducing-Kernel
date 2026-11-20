import Particles.GeneratedPremiseCertificates
import Drk.Papers.NoFreeParameters.ConstructedSelection
import Drk.Papers.NoFreeParameters.SelectedGeneratorIdentification
import Drk.Papers.NoFreeParameters.CompactReproductiveClosure

/-! Source bridge to the October 23 reduced DRK construction.

The imported DRK files are unchanged copies of that reviewed source. The
dimension-variable theorem concerns its specified kernel-and-return family;
unit anchor and trace balance are stated inside that family's existence claim.
For the particle package's actual admitted states, all certificates below are
calculated or supplied by the already existing admitted subtype. No independent
return, trace, quadratic, determinant, realization or branch assumption is added.
In particular, applying selection to this already constructed `Fin 2` state does
not constitute a second selection proof from a dimension-free abstract datum.
-/
noncomputable section
set_option autoImplicit false
namespace Particles.DRKConstructionBridge

open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open CarriedAnchorFrame CommutatorSelection KernelJetCarrier
open Particles.AdmittedAction Particles.ModeReconstruction
open scoped ActualStateTopology

/-- The source's exact selection scope, preserved without dropping its family
conditions or replacing the constructor by an arbitrary partial action. -/
theorem family_admission_iff_dimension_two (compact : Bool) (m : ℕ) :
    (∃ (State : Type) (u v : GlobalReturnSelection.Coordinate m)
      (kernelIn : State → GlobalReturnSelection.Kernel m)
      (extra : State → Prop) (next : State → State)
      (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain),
        (∑ i, Complex.normSq (u i) = 1) ∧
        (tangentGenerator u v).trace = 0 ∧ ∃ s, D.admitted s) ↔ m = 2 :=
  ConstructedSelection.unit_trace_admission_iff_dimension_two compact m

variable (compact : Bool) (Index : Type*)

/-- The dimension-variable constructor is literally the existing state's own
fixed-generator sector, including its original carried kernel and full update. -/
theorem actual_proposal_is_family_instance (s : AdmittedState compact Index) :
    GlobalReturnSelection.proposal compact 2 s.val.direction
      (companion s.val.phase s.val.direction) State.kernelIn ValidFrame
      (step compact Index s.val.phase s.val.direction) =
        GlobalReturnSuccessor.proposal compact Index s.val.phase s.val.direction :=
  GlobalReturnSelection.ch2_proposal compact Index s.val.phase s.val.direction

/-- The exact predecessor supplied by the original domain is an event of that
same dimension-variable constructor, with no added event-existence premise. -/
theorem actual_family_predecessor (s : AdmittedState compact Index) :
    ∃ p : State compact Index,
      GluedAdmitted compact Index p ∧
      (GlobalReturnSelection.proposal compact 2 s.val.direction
        (companion s.val.phase s.val.direction) State.kernelIn ValidFrame
        (step compact Index s.val.phase s.val.direction)).action p =
          some (kernel compact 3, s.val) := by
  obtain ⟨p, hp, hout⟩ :=
    (GlobalReturnSuccessor.domain compact Index s.val.phase s.val.direction
      s.property.2.1 s.property.2.2).prior (own_sector compact Index s.property)
  exact ⟨p, ⟨hp.1, hp.2.1⟩, hout⟩

/-- The actual calculated output is exact in the source's family constructor.
Its produced state is the existing particle successor. -/
theorem actual_family_output (s : AdmittedState compact Index) :
    (GlobalReturnSelection.proposal compact 2 s.val.direction
      (companion s.val.phase s.val.direction) State.kernelIn ValidFrame
      (step compact Index s.val.phase s.val.direction)).action s.val =
        some (kernel compact 3, (nextState compact Index s).val) := by
  change some (GlobalReturnSuccessor.returnedKernel compact Index s.val.phase
    s.val.direction s.val, _) = some (kernel compact 3, _)
  rw [exact_kernel_return compact Index s.val.phase s.val.direction
    s.property.2.1 s.property.2.2 (own_sector compact Index s.property)]
  rfl

/-- Full pair-carrier exhaustion follows from that actual event; it is not
supplied as a separate completeness condition. -/
theorem actual_pair_spans_tangent (s : AdmittedState compact Index) :
    Submodule.span ℂ (Set.range ![s.val.direction,
      companion s.val.phase s.val.direction]) = ⊤ :=
  ActualGeneratedCarrier.pair_span_eq_top_of_actual_output compact 2 s.val.direction
    (companion s.val.phase s.val.direction) State.kernelIn ValidFrame
    (step compact Index s.val.phase s.val.direction) s.property.1
    (actual_family_output compact Index s)

/-- Apply the source's selection-and-identification theorem to the actual state.
The unit and trace certificates are discharged here; the conclusion identifies
the same packet return and every finite section expansion. -/
theorem selected_actual_identification (s : AdmittedState compact Index) :
    ∃! δ : ℂ,
      ‖δ‖ = 1 ∧
      (tangentReturn compact Index s).val = sharedReturn δ s.val.direction ∧
      s.val.kernelIn = kernel compact 3 ∧
      GlobalReturnSelection.returnedKernel 2 s.val.direction
        (companion s.val.phase s.val.direction) State.kernelIn s.val = kernel compact 3 ∧
      ∀ (f : Section) (e : SectionPresentationTransport.Expansion compact 3 f),
        SectionPresentationTransport.evaluate compact 3 (tangentReturn compact Index s).val f e =
          KernelSectionTransport.pullback (sharedReturn δ s.val.direction) f := by
  let D := GlobalReturnSuccessor.domain compact Index s.val.phase s.val.direction
    s.property.2.1 s.property.2.2
  have hs : D.admitted s.val := own_sector compact Index s.property
  obtain ⟨hdim, δ, hδ, _⟩ :=
    SelectedGeneratorIdentification.selected_admitted_identification compact 2
      s.val.direction (companion s.val.phase s.val.direction) State.kernelIn ValidFrame
      (step compact Index s.val.phase s.val.direction) D hs s.property.2.2
      (GeneratedPremiseCertificates.stateGenerator_trace_zero compact Index s.val)
  have hid : hdim = rfl := Subsingleton.elim _ _
  rw [hid] at hδ
  rcases hδ with ⟨hnorm, hQ, hK, hsection⟩
  refine ⟨δ, ⟨hnorm, hQ, (hK s.val hs).1, (hK s.val hs).2, hsection⟩, ?_⟩
  intro δ' hδ'
  exact (SelectedGeneratorIdentification.phase_unique _ _ s.property.2.2 δ' hδ'.2.1).trans
    (SelectedGeneratorIdentification.phase_unique _ _ s.property.2.2 δ hQ).symm

/-- The unique phase recovered by selection is the phase already carried in
the actual state, not a newly chosen determinant character. -/
theorem recovered_phase_eq_carried (s : AdmittedState compact Index) :
    SelectedGeneratorIdentification.recoveredPhase s.val.direction
      (companion s.val.phase s.val.direction) = s.val.phase :=
  (SelectedGeneratorIdentification.phase_unique _ _ s.property.2.2 s.val.phase rfl).symm

/-- Unitarity and the quadratic are read from the source's actual output;
trace and determinant are calculated for this exact retained matrix. -/
theorem actual_return_certificates (s : AdmittedState compact Index) :
    (tangentReturn compact Index s).val.conjTranspose * (tangentReturn compact Index s).val = 1 ∧
      (tangentReturn compact Index s).val.trace = 0 ∧
      (tangentReturn compact Index s).val * (tangentReturn compact Index s).val = -1 ∧
      (tangentReturn compact Index s).val.det = 1 := by
  have hout := actual_family_output compact Index s
  refine ⟨ActualGeneratedCarrier.unitary_of_actual_output compact 2 s.val.direction
    (companion s.val.phase s.val.direction) State.kernelIn ValidFrame
    (step compact Index s.val.phase s.val.direction) s.property.1 hout,
    GeneratedPremiseCertificates.stateGenerator_trace_zero compact Index s.val, ?_,
    sharedReturn_det_one s.val.phase s.val.direction s.property.2.1 s.property.2.2⟩
  simpa only [neg_one_smul] using
    ActualGeneratedCarrier.quadratic_of_actual_output compact 2 s.val.direction
      (companion s.val.phase s.val.direction) State.kernelIn ValidFrame
      (step compact Index s.val.phase s.val.direction) s.property.1 hout

/-- The existing complete action realizes its calculated finite presentations
and has its proved nonempty recursive branch. These are conclusions. -/
theorem actual_branch_and_realization :
    (gluedDomain compact Index).ReproductiveBranch ∧
      Drk.DRK.Analytic.Realizes (GeneratedSectionPresentations.presentations compact Index)
        Filter.atTop (gluedProposal compact Index) :=
  ⟨glued_branch compact Index, GeneratedSectionPresentations.presentations_realize compact Index⟩

/-- Every finite presentation evaluates to the existing whole successor. -/
theorem actual_finite_evaluation (s : AdmittedState compact Index)
    (p : GeneratedSectionPresentations.Presentation s.val) :
    GeneratedSectionPresentations.value s.val p =
      (kernel compact 3, (nextState compact Index s).val) := by
  rw [GeneratedSectionPresentations.value_eq_actual_output]
  have hk := exact_kernel_return compact Index s.val.phase s.val.direction
    s.property.2.1 s.property.2.2 (own_sector compact Index s.property)
  exact Prod.ext hk rfl

/-- The selected expansion law is the actual next indexed section, not an
independently postulated matter action. -/
theorem actual_section_evaluation (s : AdmittedState compact Index) (i : Index)
    (e : SectionPresentationTransport.Expansion compact 3 (s.val.content i).val) :
    SectionPresentationTransport.evaluate compact 3 (tangentReturn compact Index s).val
      (s.val.content i).val e = ((nextState compact Index s).val.content i).val :=
  SectionPresentationTransport.evaluate_eq_pullback compact 3 _ _ e

/-- The packet's return slot is exactly the generator of its retained state. -/
theorem mode_return_eq_state_generator (m : Mode compact Index) :
    m.val.tangentReturn.val = stateGenerator m.val.state := by
  obtain ⟨s, hs⟩ := m.property
  rw [← hs]
  rfl

/-- Full-mode succession transports each retained section by the same packet
matrix identified by the source construction. -/
theorem mode_successor_section (m : Mode compact Index) (i : Index) :
    (successor compact Index m).val.state.content i =
      sectionTransport compact m.val.tangentReturn.val (m.val.state.content i) := by
  rw [successor_state, mode_return_eq_state_generator]
  rfl

/-- Compact indexed content uses the source's kernel-derived Hilbert metric. -/
theorem compact_successor_section_unitary (s : AdmittedState true Index) (i : Index) :
    CompactReproductiveHilbert.carrierFeature ((nextState true Index s).val.content i) =
      CompactReproductiveHilbert.hilbertReturn (tangentReturn true Index s).val
        (actual_return_certificates true Index s).1
        (CompactReproductiveHilbert.carrierFeature (s.val.content i)) :=
  CompactReproductiveHilbert.successor_content_unitary s.val s.property.2 i

/-- Instantiate the recent compact closure theorem on the actual admitted
state. All events retain the same generator and its calculated certificates. -/
theorem compact_actual_history (s : AdmittedState true Index) :
    (∃! h : (ℕ → State true Index) × (ℕ → Kernel),
      h.1 0 = s.val ∧ ∀ n,
        ReproductiveSpecificationSymmetry.Specification (h.1 n) (h.2 n, h.1 (n + 1))) ∧
      ∀ n : ℕ,
        let x := ((gluedProposal true Index).successor^[n]) s.val
        GluedAdmitted true Index x ∧
        (gluedProposal true Index).action x =
          some (kernel true 3, ((gluedProposal true Index).successor^[n + 1]) s.val) ∧
        stateGenerator x = (tangentReturn true Index s).val ∧
        (stateGenerator x).trace = 0 ∧
        stateGenerator x * stateGenerator x = -1 ∧ (stateGenerator x).det = 1 := by
  have h := (CompactReproductiveClosure.compact_recursive_closure Index).2.2 s.val s.property
  refine ⟨h.1, ?_⟩
  intro n
  obtain ⟨ha, hout, hgen, htrace, hsq, hdet, _⟩ := h.2 n
  exact ⟨ha, hout, hgen, htrace, hsq, hdet⟩

end Particles.DRKConstructionBridge
