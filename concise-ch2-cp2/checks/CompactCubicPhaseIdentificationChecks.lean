import Drk.Papers.NoFreeParameters.CompactCubicPhaseIdentification

open Drk.FPL Drk.FPL.CompactCubicPhaseIdentification
open GlobalReturnSuccessor IntrinsicPhaseSuccessor CompactCubicSections
open QuaternionicPhaseCharacter Filter
open scoped ActualStateTopology

#print axioms packet_admitted
#print axioms packet_probes_interior
#print axioms packet_content_spans
#print axioms produced_content_spans
#print axioms realized_content_eq
#print axioms realized_quarter_content
#print axioms linear_map_identified_of_ten_comparisons
#print axioms no_quaternionic_representation_of_ten_comparisons

/-- All fields are literal actual data, and every probe is retained. -/
example : packet.kernelIn = KernelJetCarrier.kernel true 3 ∧
    packet.phase = 1 ∧ packet.direction = ![1, 0] ∧
    ∀ i : Fin 10, (packet.content i : Section) =
      KernelJetCarrier.kernelSection true 3 (probe i) := by
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- This is a full finite carrier, not a selected two-section subspace. -/
example : Submodule.span ℂ (Set.range packet.content) = ⊤ := packet_content_spans

/-- The actual successor transports the whole spanning family. -/
example : Submodule.span ℂ (Set.range
    ((gluedProposal true (Fin 10)).successor packet).content) = ⊤ :=
  produced_content_spans

/-- The actual proposal realizes the very family used by the identification. -/
example (i : Fin 10) :
    ((gluedProposal true (Fin 10)).successor quarterPacket).content i =
      quarterTransport (((gluedProposal true (Fin 10)).successor packet).content i) :=
  realized_quarter_content _
    (GeneratedSectionPresentations.presentations_realize true (Fin 10)) i

/-- Positive consistency check: the actual full quarter map passes all tests. -/
example : ∀ i : Fin 10,
    quarterTransport (((gluedProposal true (Fin 10)).successor packet).content i) =
      ((gluedProposal true (Fin 10)).successor quarterPacket).content i := by
  intro i
  exact (realized_quarter_content _
    (GeneratedSectionPresentations.presentations_realize true (Fin 10)) i).symm

/-- A competing linear map is determined on the full carrier by ten tests. -/
example (S : Carrier →ₗ[ℂ] Carrier)
    (h : ∀ i : Fin 10, S (((gluedProposal true (Fin 10)).successor packet).content i) =
      ((gluedProposal true (Fin 10)).successor quarterPacket).content i) :
    S = quarterTransport.toLinearMap :=
  linear_map_identified_of_ten_comparisons _
    (GeneratedSectionPresentations.presentations_realize true (Fin 10)) S h

/-- No independently imposed matrix flip: the genuine quaternionic relation
and the explicit finite action comparisons supply the contradiction. -/
example (ρ : PhaseGroup →* (Carrier ≃ₗ[ℂ] Carrier))
    (h : ∀ i : Fin 10, ρ iPhase
        (((gluedProposal true (Fin 10)).successor packet).content i) =
      ((gluedProposal true (Fin 10)).successor quarterPacket).content i) : False :=
  no_quaternionic_representation_of_ten_comparisons _
    (GeneratedSectionPresentations.presentations_realize true (Fin 10)) ρ h
