import NativeJointSpecificationMembership
import NativeJointSpecificationCode

/-! Pending concrete instance. This module must not be promoted or counted as
compiled until the complete raw joint certificate has kernel acceptance. -/
noncomputable section
namespace Concise.NativeJointSpecificationSolutionMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket NativeJointSpecificationMembership

theorem solution_member {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    Member s ρ NativeJointSpecificationCode.proofCode :=
  (member_iff s ρ _).2 ⟨hs, NativeJointSpecificationCode.code_accepted⟩

theorem solution_native (compact : Bool) :
    NativeJointSectionInterpretation.NativeHolds compact Nat NativeJointSentence.sentence :=
  native_of_accepted compact NativeJointSpecificationCode.code_accepted

theorem solution_full_native (compact : Bool) :
    NativeJointGenericSentence.Sentence (NativeJointSectionInterpretation.ops compact) Nat :=
  native_full_of_accepted compact NativeJointSpecificationCode.code_accepted

theorem solution_source (Index : Type) :
    ∀ (face : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State face Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted face Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y :=
  source_of_accepted Index NativeJointSpecificationCode.code_accepted

theorem solution_member_at {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (n : Nat) :
    Member ((datum compact).orbit n s) ρ NativeJointSpecificationCode.proofCode :=
  member_at (solution_member s hs ρ) n

theorem solution_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (n : Nat) :
    sourceView ((executionDatum compact).orbit n
      (packet s ρ NativeJointSpecificationCode.proofCode formulaCode)) = (datum compact).orbit n s ∧
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (packet s ρ NativeJointSpecificationCode.proofCode formulaCode))
      ((executionDatum compact).orbit (n + 1) (packet s ρ NativeJointSpecificationCode.proofCode formulaCode)) ∧
    NativeJointMembership.ReproductiveFormulaHolds
      ((executionDatum compact).orbit n (packet s ρ NativeJointSpecificationCode.proofCode formulaCode)) ∧
    (((executionDatum compact).orbit n (packet s ρ NativeJointSpecificationCode.proofCode formulaCode)).content (.inr 0) =
      naturalSection compact formulaCode) ∧
    (((executionDatum compact).orbit n (packet s ρ NativeJointSpecificationCode.proofCode formulaCode)).content (.inr 1) =
      naturalSection compact NativeJointSpecificationCode.proofCode) ∧
    (∀ j, ((executionDatum compact).orbit n
      (packet s ρ NativeJointSpecificationCode.proofCode formulaCode)).content (.inr (j + 2)) =
      scalarSection compact (ρ j)) :=
  NativeJointMembership.member_history (solution_member s hs ρ) n

theorem solution_source_sections {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (n j : Nat) :
    ((executionDatum compact).orbit n
      (packet s ρ NativeJointSpecificationCode.proofCode formulaCode)).content (.inl j) =
      ((datum compact).orbit n s).content j :=
  NativeJointMembership.member_source_sections (solution_member s hs ρ) n j

theorem solution_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    (executionDatum compact).orbit 4
      (packet s ρ NativeJointSpecificationCode.proofCode formulaCode) =
      packet s ρ NativeJointSpecificationCode.proofCode formulaCode :=
  member_four_returns (solution_member s hs ρ)

theorem solution_exists_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ NativeJointSpecificationCode.proofCode :=
  member_exists_of_source hs ρ _ NativeJointSpecificationCode.code_accepted

end Concise.NativeJointSpecificationSolutionMembership
