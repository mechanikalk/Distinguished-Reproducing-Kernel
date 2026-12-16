import NativePositiveExecutionMembers

/-! Every old checked formula remains a member after its full proof tree is
re-encoded in the stronger verified checker. The proof header changes to the
new code; the formula, original source, scalar registers and orbit do not. -/
noncomputable section
namespace Concise.NativePositiveMembershipTransport
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeJointSyntax NativeJointCodecs NativeJointExtendedCodecs
open NativePositiveExecutionMembers NativeVerifiedExecutionMembership

theorem old_acceptance_lifts (q : Nat) (p : Formula)
    (h : NativeJointMembership.checkCode q (encodeFormula p) = true) :
    ∃ r : Nat, positiveChecker.check r (encodeFormula p) = true := by
  obtain ⟨proof,formula,_,hf,hc⟩ := NativeJointBooleanProofCodecs.rawCheck_decoded
    NativeJointRuleCodecs.finiteCombinedCodec NativeJointSectionInterpretation.inferRule
    q (encodeFormula p) h
  rw [decodeFormula_encode] at hf
  cases Option.some.inj hf
  refine ⟨encodeProof NativePositiveCodecs.codec (NativePositiveCore.embedOld proof), ?_⟩
  rw [positive_check_eq]
  unfold NativePositiveCodecs.checkCode
  rw [NativeJointBooleanProofCodecs.rawCheck_encode, NativePositiveCore.old_check_preserved]
  exact hc

theorem legacy_member_lifts {compact : Bool} {s : (datum compact).State}
    {ρ : Nat → ℂ} {q : Nat} {p : Formula} (h : NativeJointMembership.Member s ρ q p) :
    ∃ r : Nat, Member positiveChecker s ρ r p := by
  obtain ⟨r,hr⟩ := old_acceptance_lifts q p h.1
  have hs := ((NativeJointMembership.member_iff s ρ q p).1 h).1
  exact ⟨r,(member_iff positiveChecker s ρ r p).2 ⟨hs,hr⟩⟩

end Concise.NativePositiveMembershipTransport
