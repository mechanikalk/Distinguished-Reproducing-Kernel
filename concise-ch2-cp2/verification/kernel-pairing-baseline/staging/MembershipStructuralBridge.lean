import Concise.SolutionMembership

/-! Exact constructive-checker membership bridge for the current actual stored
packet. Source state, valuation, raw certificate code and complete formula syntax
are unchanged. This removes inherited checker compatibility routes from this
bridge; it does not claim empty axioms for the native geometric semantics. -/
noncomputable section
namespace Concise.MembershipStructuralBridgeDraft
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic

/-- Construct the actual stored numeral/formula witness at the packet's exact
shifted valuation. Accepted codes need no fragment or closedness restriction. -/
theorem storedHolds_constructive_packet {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (q : ℕ) (φ : NFormula)
    (hq : ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true) :
    ConstructiveStoredFormula.storedHolds (traceCertificatePacket s ρ q φ) := by
  refine ⟨encodeNFormula φ, φ, rfl, ConstructiveRoundtrip.decodeNFormula_encode φ, ?_⟩
  change NativeFormula (prepareRegisters s (fun | 0 => q | j + 1 => ρ j)) φ
  exact (nativeFormula_prepare s _ φ).2
    (ConstructiveCertifiedSoundness.encoded_sound q φ hq _)

/-- Actual reproduction remains equivalent to source admission after the
constructive certificate supplies only the stored formula's native truth. -/
theorem reproductiveHolds_constructive_packet_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (q : ℕ) (φ : NFormula)
    (hq : ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true) :
    ConstructiveStoredFormula.reproductiveHolds (traceCertificatePacket s ρ q φ) ↔
      (datum compact).Admissible s := by
  constructor
  · intro h
    exact (traceCertificatePacket_admissible_iff s ρ q φ).1
      (((executionDatum compact).admissible_iff_reproduces _).mpr h.1)
  · intro hs
    exact ⟨((executionDatum compact).admissible_iff_reproduces _).mp
      ((traceCertificatePacket_admissible_iff s ρ q φ).2 hs),
      storedHolds_constructive_packet s ρ q φ hq⟩

/-- The exact current ProofMember, with the same actual source, valuation,
raw proof code and full formula, using its own constructive checker on the RHS. -/
theorem proofMember_constructive_iff {compact : Bool}
    (s : (datum compact).State) (ρ : ℕ → ℕ) (q : ℕ) (φ : NFormula) :
    SolutionMembership.ProofMember s ρ q φ ↔
      (datum compact).Admissible s ∧
        ConstructiveCodecs.checkTraceProofCode q (encodeNFormula φ) = true := by
  constructor
  · intro h
    exact ⟨(reproductiveHolds_constructive_packet_iff s ρ q φ h.1).1 h.2, h.1⟩
  · rintro ⟨hs, hq⟩
    exact ⟨hq, (reproductiveHolds_constructive_packet_iff s ρ q φ hq).2 hs⟩

end Concise.MembershipStructuralBridgeDraft
