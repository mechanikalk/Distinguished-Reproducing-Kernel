import NativeJointSpecificationCertificate
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs
import NativeJointBooleanCheckerEquivalence

/-! Actual numeral codes for the unchanged joint sentence and its complete raw
proof. Acceptance is transferred by exact codec roundtrips; the potentially
large numerals are not materialized or presented as a runtime benchmark. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeJointSpecificationCode
open NativeJointSpecificationCertificate
open NativeJointCodecs NativeJointExtendedCodecs

def codec := NativeJointRuleCodecs.finiteCombinedCodec
def formulaCode : Nat := encodeFormula NativeJointSentence.sentence
def proofCode : Nat := encodeProof codec certificate
def checkCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck codec inferRule

/-- Direct structural evaluation keeps its computational acceptance separate
from the logical axioms used by the universal equivalence theorem. -/
def structuralRawCheck {Rule : Type} (c : RuleCodec Rule)
    (infer : NativeJointExtensible.RuleInference Rule) (q f : Nat) : Bool :=
  match decodeProof c q, decodeFormula f with
  | some proof, some formula => NativeJointStructuralChecker.check infer proof formula
  | _, _ => false

/-- Establish the roundtrip before instantiating the potentially enormous codes. -/
theorem structuralRawCheck_encode {Rule : Type} (c : RuleCodec Rule)
    (infer : NativeJointExtensible.RuleInference Rule)
    (proof : NativeJointExtensible.Proof Rule) (formula : NativeJointSyntax.Formula) :
    structuralRawCheck c infer (encodeProof c proof) (encodeFormula formula) =
      NativeJointStructuralChecker.check infer proof formula := by
  unfold structuralRawCheck
  rw [decodeProof_encode, decodeFormula_encode]

def structuralCheckCode : Nat → Nat → Bool := structuralRawCheck codec inferRule

theorem formula_decodes : decodeFormula formulaCode = some NativeJointSentence.sentence :=
  decodeFormula_encode NativeJointSentence.sentence

theorem proof_decodes : decodeProof codec proofCode = some certificate :=
  decodeProof_encode codec certificate

theorem code_accepted : checkCode proofCode formulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec inferRule certificate
    NativeJointSentence.sentence).trans accepted

theorem code_accepted_structural : structuralCheckCode proofCode formulaCode = true :=
  (structuralRawCheck_encode codec inferRule certificate NativeJointSentence.sentence).trans
    NativeJointSpecificationStructuralAccepted.accepted

theorem structuralCheckCode_eq_checkCode (q f : Nat) :
    structuralCheckCode q f = checkCode q f := by
  unfold structuralCheckCode structuralRawCheck checkCode NativeJointBooleanProofCodecs.rawCheck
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
