import NativeJointMembership
import NativeJointSpecificationSoundness

/-! The complete joint sentence as an arbitrary-code reproductive member.
The actual decoded Boolean proof implies native section truth and the full
source specification. This module imports no fixed joint certificate and supplies
no accepted witness; source admission and scalar interpretation remain explicit. -/
noncomputable section
namespace Concise.NativeJointSpecificationMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket

def formulaCode : Nat := NativeJointCodecs.encodeFormula NativeJointSentence.sentence
abbrev checkCode : Nat → Nat → Bool := NativeJointMembership.checkCode

theorem decoded_of_accepted {q : Nat} (h : checkCode q formulaCode = true) :
    ∃ proof, NativeJointExtendedCodecs.decodeProof NativeJointRuleCodecs.finiteCombinedCodec q = some proof ∧
      NativeJointBooleanChecker.check NativeJointSectionInterpretation.inferRule proof
        NativeJointSentence.sentence = true := by
  obtain ⟨proof, formula, hp, hf, hc⟩ :=
    NativeJointBooleanProofCodecs.rawCheck_decoded NativeJointRuleCodecs.finiteCombinedCodec
      NativeJointSectionInterpretation.inferRule q formulaCode h
  rw [formulaCode, NativeJointCodecs.decodeFormula_encode] at hf
  cases Option.some.inj hf
  exact ⟨proof, hp, hc⟩

abbrev Member {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) (q : Nat) : Prop :=
  NativeJointMembership.Member s ρ q NativeJointSentence.sentence

theorem member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) (q : Nat) :
    Member s ρ q ↔ (datum compact).Admissible s ∧
      checkCode q formulaCode = true :=
  NativeJointMembership.member_iff s ρ q NativeJointSentence.sentence

theorem native_of_accepted (compact : Bool) {q : Nat}
    (h : checkCode q formulaCode = true) :
    NativeJointSectionInterpretation.NativeHolds compact Nat NativeJointSentence.sentence :=
  NativeJointMembership.accepted_sound compact h

theorem source_of_accepted (Index : Type) {q : Nat}
    (h : checkCode q formulaCode = true) :
    ∀ (face : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State face Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted face Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y := by
  obtain ⟨proof, _, hc⟩ := decoded_of_accepted h
  exact NativeJointSpecificationSoundness.source_of_accepted Index proof hc

theorem member_native {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} (h : Member s ρ q) :
    NativeJointSectionInterpretation.NativeHolds compact Nat NativeJointSentence.sentence :=
  NativeJointMembership.member_native h

theorem member_source {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} (h : Member s ρ q) (Index : Type) :
    ∀ (face : Bool) (t : Drk.FPL.GlobalReturnSuccessor.State face Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted face Index t →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification t y :=
  source_of_accepted Index h.1

theorem native_full_of_accepted (compact : Bool) {q : Nat}
    (h : checkCode q formulaCode = true) :
    NativeJointGenericSentence.Sentence (NativeJointSectionInterpretation.ops compact) Nat := by
  obtain ⟨proof, _, hc⟩ := decoded_of_accepted h
  exact NativeJointSpecificationSoundness.generic_of_accepted
    (NativeJointSectionInterpretation.ops compact)
    (NativeJointSectionInterpretation.interpretation compact) proof hc

theorem member_at {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} (h : Member s ρ q) (n : Nat) :
    Member ((datum compact).orbit n s) ρ q := NativeJointMembership.member_at h n

theorem member_four_returns {compact : Bool} {s : (datum compact).State} {ρ : Nat → ℂ}
    {q : Nat} (h : Member s ρ q) :
    (executionDatum compact).orbit 4 (packet s ρ q formulaCode) = packet s ρ q formulaCode :=
  NativeJointMembership.member_four_returns h

theorem member_exists_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s)
    (ρ : Nat → ℂ) (q : Nat) (h : checkCode q formulaCode = true) :
    ∃ s : (datum compact).State, Member s ρ q :=
  NativeJointMembership.member_exists_of_source hs ρ q _ h

end Concise.NativeJointSpecificationMembership
