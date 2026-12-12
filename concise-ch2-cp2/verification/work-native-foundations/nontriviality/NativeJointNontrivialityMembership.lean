import NativeJointNontrivialityCode
import NativeJointNontrivialityMeaning
import NativeJointMembership

/-! The closed conditional anisotropy -> existence of a nonzero point ->
halving is an actual member of the unchanged execution datum. Nonzero-point
existence supplies the earlier diagonal guard through native proof data.
Anisotropy and that existence remain antecedents. Source admission and history
premises are unchanged; semantic interpretation still uses the existing model. -/
noncomputable section
namespace Concise.NativeJointNontrivialityMembership
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeGeometryPacket
open NativeJointNontrivialityCode (formulaCode proofCode)
open NativeJointNontriviality (sentence)

abbrev Member {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) : Prop :=
  NativeJointMembership.Member s ρ proofCode sentence

theorem member_iff {compact : Bool} (s : (datum compact).State) (ρ : Nat → ℂ) :
    Member s ρ ↔ (datum compact).Admissible s := by
  constructor
  · intro h
    exact ((NativeJointMembership.member_iff s ρ proofCode sentence).1 h).1
  · intro hs
    exact (NativeJointMembership.member_iff s ρ proofCode sentence).2
      ⟨hs, NativeJointNontrivialityCode.code_accepted⟩

theorem solution_member {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) : Member s ρ :=
  (member_iff s ρ).2 hs

theorem solution_native (compact : Bool) :
    NativeJointSectionInterpretation.NativeHolds compact Nat sentence :=
  NativeJointMembership.accepted_sound compact NativeJointNontrivialityCode.code_accepted

theorem solution_full_native (compact : Bool) :
    NativeJointNontrivialityMeaning.Full (NativeJointSectionInterpretation.ops compact) :=
  (NativeJointNontrivialityMeaning.sentence_meaning (Index := Nat)
    (NativeJointSectionInterpretation.ops compact)).mp (solution_native compact)

theorem solution_member_at {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (n : Nat) :
    Member ((datum compact).orbit n s) ρ :=
  NativeJointMembership.member_at (solution_member s hs ρ) n

theorem solution_history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (n : Nat) :
    sourceView ((executionDatum compact).orbit n (packet s ρ proofCode formulaCode)) =
      (datum compact).orbit n s ∧
    (executionDatum compact).Event
      ((executionDatum compact).orbit n (packet s ρ proofCode formulaCode))
      ((executionDatum compact).orbit (n + 1) (packet s ρ proofCode formulaCode)) ∧
    NativeJointMembership.ReproductiveFormulaHolds
      ((executionDatum compact).orbit n (packet s ρ proofCode formulaCode)) ∧
    (((executionDatum compact).orbit n (packet s ρ proofCode formulaCode)).content (.inr 0) =
      naturalSection compact formulaCode) ∧
    (((executionDatum compact).orbit n (packet s ρ proofCode formulaCode)).content (.inr 1) =
      naturalSection compact proofCode) ∧
    (∀ j, ((executionDatum compact).orbit n (packet s ρ proofCode formulaCode)).content (.inr (j + 2)) =
      scalarSection compact (ρ j)) :=
  NativeJointMembership.member_history (solution_member s hs ρ) n

theorem solution_source_sections {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (n j : Nat) :
    ((executionDatum compact).orbit n (packet s ρ proofCode formulaCode)).content (.inl j) =
      ((datum compact).orbit n s).content j :=
  NativeJointMembership.member_source_sections (solution_member s hs ρ) n j

theorem solution_four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    (executionDatum compact).orbit 4 (packet s ρ proofCode formulaCode) =
      packet s ρ proofCode formulaCode :=
  NativeJointMembership.member_four_returns (solution_member s hs ρ)

theorem solution_exists_of_source {compact : Bool}
    (hs : ∃ s : (datum compact).State, (datum compact).Admissible s) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, Member s ρ :=
  NativeJointMembership.member_exists_of_source hs ρ proofCode sentence
    NativeJointNontrivialityCode.code_accepted

#print axioms member_iff
#print axioms solution_member
#print axioms solution_native
#print axioms solution_full_native
#print axioms solution_member_at
#print axioms solution_history
#print axioms solution_source_sections
#print axioms solution_four_returns
#print axioms solution_exists_of_source
end Concise.NativeJointNontrivialityMembership
