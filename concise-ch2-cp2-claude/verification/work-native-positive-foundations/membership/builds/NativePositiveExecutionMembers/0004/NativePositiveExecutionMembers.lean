import NativeVerifiedExecutionMembership
import NativePositiveSectionMeaning
import NativePositiveCodecs

/-! Accepted positive-foundation certificates are members of the original
execution datum under the explicitly named stronger verified checker. Source
states, scalar sections, packets, successor and orbit are unchanged. This is
not acceptance by the former fixed checker and not primitive scalar recovery. -/
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativePositiveExecutionMembers
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open NativeJointSyntax NativeJointCodecs NativeGeometryPacket
open NativeVerifiedExecutionMembership NativePositiveCertificates NativePositiveCodecs

def positiveChecker : VerifiedChecker :=
  fromRules codec NativePositiveCore.extendedInfer NativePositiveSectionMeaning.rules_sound

theorem positive_check_eq (q f : Nat) : positiveChecker.check q f = NativePositiveCodecs.checkCode q f := rfl

/-- The three formulas are selected only to name the proved certificates; every
case below is accepted by decoding and checking its complete proof tree. -/
inductive Foundation where
  | anisotropy | nonzeroTwo | halving

def formula : Foundation → Formula
  | .anisotropy => anisotropySentence
  | .nonzeroTwo => nonzeroTwoSentence
  | .halving => halvingSentence

def proofCode : Foundation → Nat
  | .anisotropy => anisotropyProofCode
  | .nonzeroTwo => nonzeroTwoProofCode
  | .halving => halvingProofCode

theorem accepted (f : Foundation) :
    positiveChecker.check (proofCode f) (encodeFormula (formula f)) = true := by
  rw [positive_check_eq]
  cases f with
  | anisotropy => simpa only [proofCode, formula, anisotropyFormulaCode] using anisotropy_code_accepted
  | nonzeroTwo => simpa only [proofCode, formula, nonzeroTwoFormulaCode] using nonzeroTwo_code_accepted
  | halving => simpa only [proofCode, formula, halvingFormulaCode] using halving_code_accepted

theorem native (compact : Bool) (f : Foundation) :
    NativeJointSectionInterpretation.NativeHolds compact Nat (formula f) :=
  positiveChecker.sound compact (accepted f)

theorem member {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (f : Foundation) :
    Member positiveChecker s ρ (proofCode f) (formula f) :=
  (member_iff positiveChecker s ρ _ _).2 ⟨hs,accepted f⟩

/-- No extra source-existence premise: the original datum supplies a source. -/
theorem members_exist (compact : Bool) (ρ : Nat → ℂ) :
    ∃ s : (datum compact).State, ∀ f : Foundation,
      Member positiveChecker s ρ (proofCode f) (formula f) := by
  obtain ⟨s,hs⟩ := (datum compact).nonempty
  exact ⟨s,fun f => member s hs ρ f⟩

theorem history {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (f : Foundation) (n : Nat) :
    sourceView ((executionDatum compact).orbit n (packet s ρ (proofCode f) (encodeFormula (formula f)))) =
        (datum compact).orbit n s ∧
      (executionDatum compact).Event
        ((executionDatum compact).orbit n (packet s ρ (proofCode f) (encodeFormula (formula f))))
        ((executionDatum compact).orbit (n + 1) (packet s ρ (proofCode f) (encodeFormula (formula f)))) ∧
      ReproductiveFormulaHolds positiveChecker
        ((executionDatum compact).orbit n (packet s ρ (proofCode f) (encodeFormula (formula f)))) ∧
      (((executionDatum compact).orbit n (packet s ρ (proofCode f) (encodeFormula (formula f)))).content (.inr 0) =
        naturalSection compact (encodeFormula (formula f))) ∧
      (((executionDatum compact).orbit n (packet s ρ (proofCode f) (encodeFormula (formula f)))).content (.inr 1) =
        naturalSection compact (proofCode f)) ∧
      (∀ j, ((executionDatum compact).orbit n (packet s ρ (proofCode f) (encodeFormula (formula f)))).content
        (.inr (j + 2)) = scalarSection compact (ρ j)) :=
  member_history positiveChecker (member s hs ρ f) n

theorem four_returns {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (ρ : Nat → ℂ) (f : Foundation) :
    (executionDatum compact).orbit 4 (packet s ρ (proofCode f) (encodeFormula (formula f))) =
      packet s ρ (proofCode f) (encodeFormula (formula f)) :=
  member_four_returns positiveChecker (member s hs ρ f)

end Concise.NativePositiveExecutionMembers
