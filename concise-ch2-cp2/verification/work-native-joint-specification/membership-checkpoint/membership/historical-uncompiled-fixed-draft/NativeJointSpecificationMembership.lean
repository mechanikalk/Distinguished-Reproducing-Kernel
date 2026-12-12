import NativeJointMembership
import NativeJointSpecificationCode
import NativeJointSpecificationMeaning

/-! The complete encoded joint sentence in the actual reproductive packet.
Arbitrary accepted codes imply native section truth and the full source
specification; the fixed certificate supplies a separate concrete instance.
Source admission, the complex scalar interpretation, and primitive realization
coverage are not derived by this membership construction. -/
noncomputable section
namespace Concise.NativeJointSpecificationMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket

abbrev Member {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) (q : Nat) : Prop :=
  NativeJointMembership.Member s ρ q NativeJointSentence.sentence

theorem member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) (q : Nat) :
    Member s ρ q ↔ (datum compact).Admissible s ∧
      NativeJointSpecificationCode.checkCode q NativeJointSpecificationCode.formulaCode = true :=
  NativeJointMembership.member_iff s ρ q NativeJointSentence.sentence

theorem native_of_accepted (compact : Bool) {q : Nat}
    (h : NativeJointSpecificationCode.checkCode q NativeJointSpecificationCode.formulaCode = true) :
    NativeJointSectionInterpretation.NativeHolds compact Nat NativeJointSentence.sentence :=
  NativeJointMembership.accepted_sound compact h

theorem source_of_accepted (Index : Type) {q : Nat}
    (h : NativeJointSpecificationCode.checkCode q NativeJointSpecificationCode.formulaCode = true) :
    ∀ (face : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State face Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted face Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y := by
  obtain ⟨proof, _, hc⟩ := NativeJointSpecificationCode.decoded_of_accepted h
  exact NativeJointSpecificationMeaning.source_of_accepted Index proof hc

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

theorem solution_member {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    Member s ρ NativeJointSpecificationCode.proofCode :=
  (member_iff s ρ _).2 ⟨hs, NativeJointSpecificationCode.code_accepted⟩

theorem solution_member_at {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (n : Nat) :
    Member ((datum compact).orbit n s) ρ NativeJointSpecificationCode.proofCode :=
  NativeJointMembership.member_at (solution_member s hs ρ) n

theorem solution_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    (executionDatum compact).orbit 4
      (packet s ρ NativeJointSpecificationCode.proofCode NativeJointSpecificationCode.formulaCode) =
      packet s ρ NativeJointSpecificationCode.proofCode NativeJointSpecificationCode.formulaCode :=
  NativeJointMembership.member_four_returns (solution_member s hs ρ)

theorem solution_exists_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ NativeJointSpecificationCode.proofCode :=
  NativeJointMembership.member_exists_of_source hs ρ _ _ NativeJointSpecificationCode.code_accepted

end Concise.NativeJointSpecificationMembership
