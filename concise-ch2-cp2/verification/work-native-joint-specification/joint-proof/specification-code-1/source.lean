import NativeJointSpecificationCertificate
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs
import NativeJointBooleanCheckerEquivalence

/-! Actual numeral codes for the unchanged joint sentence and its complete raw
proof. Acceptance is transferred by exact codec roundtrips; the potentially
large numerals are not materialized or presented as a runtime benchmark. -/
namespace Concise.NativeJointSpecificationCode
open NativeJointSpecificationCertificate
open NativeJointCodecs NativeJointExtendedCodecs

def codec := NativeJointRuleCodecs.finiteCombinedCodec
def formulaCode : Nat := encodeFormula NativeJointSentence.sentence
def proofCode : Nat := encodeProof codec certificate
def checkCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck codec inferRule

/-- Direct structural evaluation keeps its computational acceptance separate
from the logical axioms used by the universal equivalence theorem. -/
def structuralCheckCode (q f : Nat) : Bool :=
  match decodeProof codec q, decodeFormula f with
  | some proof, some formula => NativeJointStructuralChecker.check inferRule proof formula
  | _, _ => false

theorem formula_decodes : decodeFormula formulaCode = some NativeJointSentence.sentence :=
  decodeFormula_encode NativeJointSentence.sentence

theorem proof_decodes : decodeProof codec proofCode = some certificate :=
  decodeProof_encode codec certificate

theorem code_accepted : checkCode proofCode formulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec inferRule certificate
    NativeJointSentence.sentence).trans accepted

theorem code_accepted_structural : structuralCheckCode proofCode formulaCode = true := by
  unfold structuralCheckCode
  rw [proof_decodes, formula_decodes]
  exact NativeJointSpecificationStructuralAccepted.accepted

theorem structuralCheckCode_eq_checkCode (q f : Nat) :
    structuralCheckCode q f = checkCode q f := by
  unfold structuralCheckCode checkCode NativeJointBooleanProofCodecs.rawCheck
  cases decodeProof codec q <;> cases decodeFormula f <;>
    simp only [NativeJointStructuralChecker.check_eq_boolean]

theorem decoded_of_accepted {q : Nat} (h : checkCode q formulaCode = true) :
    ∃ proof, decodeProof codec q = some proof ∧
      NativeJointBooleanChecker.check inferRule proof NativeJointSentence.sentence = true := by
  obtain ⟨proof, formula, hp, hf, hc⟩ :=
    NativeJointBooleanProofCodecs.rawCheck_decoded codec inferRule q formulaCode h
  rw [formula_decodes] at hf
  cases Option.some.inj hf
  exact ⟨proof, hp, hc⟩

/-- The same encoded proof is also accepted by the original evaluator. -/
theorem code_accepted_original :
    NativeJointExtendedCodecs.rawCheck codec inferRule proofCode formulaCode = true :=
  (NativeJointExtendedCodecs.rawCheck_encode codec inferRule certificate
    NativeJointSentence.sentence).trans
      ((NativeJointBooleanChecker.check_eq_old inferRule certificate
        NativeJointSentence.sentence).symm.trans accepted)

end Concise.NativeJointSpecificationCode
