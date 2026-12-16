import Drk.Papers.NoFreeParameters.CompactCubicTransport
import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations
import Drk.Papers.NoFreeParameters.ActualStateTopology

/-!
Finite identification on the FULL actual compact cubic section carrier.
The packet retains ten calculated interior probes; its produced sections span
the carrier because the actual return is unitary. Realization of the SAME
generated presentation family identifies the corresponding actual outputs.
Thus ten explicit candidate action comparisons determine the full quarter
input transport. These comparisons are still requirements on a candidate
representation, not consequences asserted for an arbitrary H/O realization.
The packet has nonaxial content and is not an anchor-stabilizer-fixed packet.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CompactCubicPhaseIdentification

open Matrix Filter GlobalReturnSuccessor IntrinsicPhaseSuccessor
open ActualSuccessorCovariance KernelSectionTransport KernelJetCarrier
open CompactCubicSections CompactCubicTransport QuaternionicPhaseEmbedding ActualPhaseCharacter
open QuaternionicPhaseCharacter
open scoped ActualStateTopology

abbrev Carrier := sectionSpan true
abbrev PacketState := State true (Fin 10)

/-- The literal actual compact input: phase one, first coordinate anchor, and
all ten interior probes, with the same degree-three internal kernel. -/
-- Review role: SUPPORT | CompactCubicPhaseIdentification.packet
def packet : PacketState := sectionCandidate true (Fin 10) probe

/-- The actual quarter input acts on every retained field of this packet. -/
-- Review role: SUPPORT | CompactCubicPhaseIdentification.quarterPacket
def quarterPacket : PacketState := transportState true (Fin 10)
  (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) packet

/-- Full compact section transport, expressed as a complex-linear equivalence. -/
-- Review role: SUPPORT | CompactCubicPhaseIdentification.quarterTransport
def quarterTransport : Carrier ≃ₗ[ℂ] Carrier :=
  actualCarrierEquiv.symm.trans (quarterInput.trans actualCarrierEquiv)

private theorem quarterTransport_apply (f : Carrier) :
    quarterTransport f = sectionTransport true
      (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ) f := by
  obtain ⟨g, rfl⟩ := actualCarrierEquiv.surjective f
  simpa [quarterTransport] using quarterInput_eq_sectionTransport g

private theorem quarterTransport_symm_apply (f : Carrier) :
    quarterTransport.symm f = sectionTransport true
      (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose f := by
  obtain ⟨g, rfl⟩ := actualCarrierEquiv.surjective f
  simpa [quarterTransport] using quarterInput_inverse_eq_sectionTransport g

/-- Admission is proved from the packet fields, not supplied as a premise. -/
-- Review role: BRIDGE | CompactCubicPhaseIdentification.packet_admitted
theorem packet_admitted : GluedAdmitted true (Fin 10) packet :=
  sectionCandidate_admitted true (Fin 10) probe

/-- Every retained label is in the common interior chart. -/
-- Review role: BRIDGE | CompactCubicPhaseIdentification.packet_probes_interior
theorem packet_probes_interior (i : Fin 10) :
    ∑ j, Complex.normSq (probe i j) < 1 := probes_inside_ball i

/-- The ten retained sections span the whole actual compact carrier. -/
-- Review role: MAIN | CompactCubicPhaseIdentification.packet_content_spans
theorem packet_content_spans :
    Submodule.span ℂ (Set.range packet.content) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff (sectionSpan true) _).mpr
  exact probe_sections_span_eq.trans kernel_sections_span_eq.symm

private def transportLinear (U : Matrix (Fin 2) (Fin 2) ℂ) : Carrier →ₗ[ℂ] Carrier where
  toFun := sectionTransport true U
  map_add' f g := by apply Subtype.ext; exact (pullback U).map_add f g
  map_smul' a f := by apply Subtype.ext; exact (pullback U).map_smul a f

private theorem transport_surjective (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) : Function.Surjective (transportLinear U) := by
  intro f
  refine ⟨sectionTransport true U.conjTranspose f, ?_⟩
  apply Subtype.ext
  funext z
  change (f : Section) (U.conjTranspose.conjTranspose.mulVec
    (U.conjTranspose.mulVec z)) = (f : Section) z
  rw [conjTranspose_conjTranspose, mulVec_mulVec, mul_eq_one_comm.mp hU, one_mulVec]

/-- Rank is preserved by the SAME state-generated return acting on every
content entry. No independent-frame or nondegeneracy premise is supplied. -/
-- Review role: MAIN | CompactCubicPhaseIdentification.produced_content_spans
theorem produced_content_spans :
    Submodule.span ℂ (Set.range
      ((gluedProposal true (Fin 10)).successor packet).content) = ⊤ := by
  let U := sharedReturn packet.phase packet.direction
  have hU : U.conjTranspose * U = 1 :=
    sharedReturn_unitary _ _ packet_admitted.2.1 packet_admitted.2.2
  have hmap := congrArg (Submodule.map (transportLinear U)) packet_content_spans
  rw [Submodule.map_span, Submodule.map_top,
    LinearMap.range_eq_top.mpr (transport_surjective U hU)] at hmap
  simpa only [← Set.range_comp, Function.comp_def] using hmap

private theorem realized_successor_eq
    (P : DRK.ClosureProposal Kernel PacketState)
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations true (Fin 10)) atTop P)
    (s : PacketState) :
    P.successor s = (gluedProposal true (Fin 10)).successor s := by
  have hactual : (gluedProposal true (Fin 10)).action s =
      some (gluedKernel true (Fin 10) s, (gluedProposal true (Fin 10)).successor s) := rfl
  have hout := (hreal _ _).mpr
    (((GeneratedSectionPresentations.presentations_realize true (Fin 10)) _ _).mp hactual)
  exact P.successor_of_output hout

/-- Same-family realization identifies the complete produced content before
any spatial derivative is taken. -/
-- Review role: BRIDGE | CompactCubicPhaseIdentification.realized_content_eq
theorem realized_content_eq
    (P : DRK.ClosureProposal Kernel PacketState)
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations true (Fin 10)) atTop P)
    (s : PacketState) (i : Fin 10) :
    (P.successor s).content i =
      ((gluedProposal true (Fin 10)).successor s).content i := by
  rw [realized_successor_eq P hreal s]

/-- The quarter-input output is the calculated pullback of each original
produced section. Both inputs are realized by the SAME family. -/
-- Review role: MAIN | CompactCubicPhaseIdentification.realized_quarter_content
theorem realized_quarter_content
    (P : DRK.ClosureProposal Kernel PacketState)
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations true (Fin 10)) atTop P)
    (i : Fin 10) :
    (P.successor quarterPacket).content i =
      quarterTransport ((P.successor packet).content i) := by
  rw [realized_successor_eq P hreal quarterPacket,
    realized_successor_eq P hreal packet, quarterTransport_apply]
  exact congrArg (fun s : PacketState => s.content i)
    (glued_successor_covariance true (Fin 10) _ (axisEmbedding iCircle).property.1
      packet_admitted)

/-- Only ten action comparisons remain: since the realized produced probes
span the full carrier, these determine the entire candidate linear map. -/
-- Review role: MAIN | CompactCubicPhaseIdentification.linear_map_identified_of_ten_comparisons
theorem linear_map_identified_of_ten_comparisons
    (P : DRK.ClosureProposal Kernel PacketState)
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations true (Fin 10)) atTop P)
    (S : Carrier →ₗ[ℂ] Carrier)
    (hcompare : ∀ i : Fin 10, S ((P.successor packet).content i) =
      (P.successor quarterPacket).content i) :
    S = quarterTransport.toLinearMap := by
  apply LinearMap.ext_on_range (v := (P.successor packet).content)
  · simpa only [realized_successor_eq P hreal packet] using produced_content_spans
  · intro i
    exact (hcompare i).trans (realized_quarter_content P hreal i)

/-- A genuine quaternionic group representation cannot pass those ten tests.
The inversion relation is derived from the group law, not supplied separately. -/
-- Review role: MAIN | CompactCubicPhaseIdentification.no_quaternionic_representation_of_ten_comparisons
theorem no_quaternionic_representation_of_ten_comparisons
    (P : DRK.ClosureProposal Kernel PacketState)
    (hreal : DRK.Analytic.Realizes
      (GeneratedSectionPresentations.presentations true (Fin 10)) atTop P)
    (ρ : PhaseGroup →* (Carrier ≃ₗ[ℂ] Carrier))
    (hcompare : ∀ i : Fin 10, ρ iPhase ((P.successor packet).content i) =
      (P.successor quarterPacket).content i) : False := by
  have hi : ρ iPhase = quarterTransport := by
    apply LinearEquiv.toLinearMap_injective
    exact linear_map_identified_of_ten_comparisons P hreal (ρ iPhase).toLinearMap hcompare
  have hrel := congrArg ρ j_conjugates_i_to_inverse
  simp only [map_mul, map_inv, hi] at hrel
  apply no_actual_sectionTransport_inverter (ρ jPhase)
  intro f
  rw [← quarterTransport_apply, ← quarterTransport_symm_apply]
  have heq := congrArg (fun L : Carrier ≃ₗ[ℂ] Carrier => L (ρ jPhase f)) hrel
  simpa only [LinearEquiv.mul_apply, LinearEquiv.coe_inv,
    LinearEquiv.symm_apply_apply] using heq

end Drk.FPL.CompactCubicPhaseIdentification
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
