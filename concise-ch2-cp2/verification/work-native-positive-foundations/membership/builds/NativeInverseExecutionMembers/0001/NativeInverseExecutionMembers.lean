import NativePositiveExecutionMembers
import NativeInverseCodes

/-! Two-sided inverse laws and inverse uniqueness, carried as exact checked
proof codes by the unchanged original execution datum. Their nonzero guard is
part of each universally quantified sentence. No positive rule is used by these
proof trees; the named positive checker accepts their old-rule embeddings. -/
noncomputable section
namespace Concise.NativeInverseExecutionMembers
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeJointCodecs NativeVerifiedExecutionMembership NativePositiveExecutionMembers
open NativeInverseCertificates NativeInverseCodes

theorem inverse_accepted : positiveChecker.check inverseProofCode (encodeFormula inverseSentence) = true := by
  rw [positive_check_eq]
  exact inverse_code_accepted

theorem unique_accepted : positiveChecker.check uniqueProofCode (encodeFormula uniqueSentence) = true := by
  rw [positive_check_eq]
  exact unique_code_accepted

theorem inverse_member {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    Member positiveChecker s ρ inverseProofCode inverseSentence :=
  (member_iff positiveChecker s ρ _ _).2 ⟨hs,inverse_accepted⟩

theorem unique_member {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) :
    Member positiveChecker s ρ uniqueProofCode uniqueSentence :=
  (member_iff positiveChecker s ρ _ _).2 ⟨hs,unique_accepted⟩

/-- All five positive/inverse certificates use a common actual admitted source. -/
theorem all_members_exist (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State,
      (∀ f : Foundation, Member positiveChecker s ρ (proofCode f) (formula f)) ∧
      Member positiveChecker s ρ inverseProofCode inverseSentence ∧
      Member positiveChecker s ρ uniqueProofCode uniqueSentence := by
  obtain ⟨s,hs⟩ := (datum compact).nonempty
  exact ⟨s,fun f => member s hs ρ f,inverse_member s hs ρ,unique_member s hs ρ⟩

end Concise.NativeInverseExecutionMembers
