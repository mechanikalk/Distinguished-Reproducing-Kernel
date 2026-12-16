import NativeInverseCertificates
import NativePositiveCodecs

/-! Exact old-calculus inverse certificates and their tag-only embeddings into
the positive checker. The mapped trees use no new positive rule and are checked
independently. Both codec routes retain the stated nonzero antecedent. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeInverseCodes
open NativeJointSyntax NativeJointCodecs NativeJointExtendedCodecs
open NativeInverseCertificates

def inverseFormulaCode : Nat := encodeFormula inverseSentence
def uniqueFormulaCode : Nat := encodeFormula uniqueSentence

def oldCodec := NativeJointRuleCodecs.combinedCodec
def oldCheckCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck
  oldCodec NativeJointCombinedCore.inferRule
def oldInverseProofCode : Nat := encodeProof oldCodec inverseCertificate
def oldUniqueProofCode : Nat := encodeProof oldCodec uniqueCertificate

def positiveInverseCertificate := NativePositiveCore.embedCombined inverseCertificate
def positiveUniqueCertificate := NativePositiveCore.embedCombined uniqueCertificate

def inverseProofCode : Nat := encodeProof NativePositiveCodecs.codec positiveInverseCertificate
def uniqueProofCode : Nat := encodeProof NativePositiveCodecs.codec positiveUniqueCertificate

theorem inverse_formula_decodes : decodeFormula inverseFormulaCode = some inverseSentence :=
  decodeFormula_encode inverseSentence
theorem unique_formula_decodes : decodeFormula uniqueFormulaCode = some uniqueSentence :=
  decodeFormula_encode uniqueSentence

theorem old_inverse_proof_decodes : decodeProof oldCodec oldInverseProofCode = some inverseCertificate :=
  decodeProof_encode oldCodec inverseCertificate
theorem old_unique_proof_decodes : decodeProof oldCodec oldUniqueProofCode = some uniqueCertificate :=
  decodeProof_encode oldCodec uniqueCertificate

theorem old_inverse_code_accepted : oldCheckCode oldInverseProofCode inverseFormulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode oldCodec NativeJointCombinedCore.inferRule
    inverseCertificate inverseSentence).trans inverse_accepted

theorem old_unique_code_accepted : oldCheckCode oldUniqueProofCode uniqueFormulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode oldCodec NativeJointCombinedCore.inferRule
    uniqueCertificate uniqueSentence).trans unique_accepted

theorem positive_inverse_accepted : NativeJointBooleanChecker.check NativePositiveCore.extendedInfer
    positiveInverseCertificate inverseSentence = true := by decide

theorem positive_unique_accepted : NativeJointBooleanChecker.check NativePositiveCore.extendedInfer
    positiveUniqueCertificate uniqueSentence = true := by decide

theorem inverse_proof_decodes : decodeProof NativePositiveCodecs.codec inverseProofCode =
    some positiveInverseCertificate := decodeProof_encode NativePositiveCodecs.codec positiveInverseCertificate

theorem unique_proof_decodes : decodeProof NativePositiveCodecs.codec uniqueProofCode =
    some positiveUniqueCertificate := decodeProof_encode NativePositiveCodecs.codec positiveUniqueCertificate

theorem inverse_code_accepted : NativePositiveCodecs.checkCode inverseProofCode inverseFormulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode NativePositiveCodecs.codec NativePositiveCore.extendedInfer
    positiveInverseCertificate inverseSentence).trans positive_inverse_accepted

theorem unique_code_accepted : NativePositiveCodecs.checkCode uniqueProofCode uniqueFormulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode NativePositiveCodecs.codec NativePositiveCore.extendedInfer
    positiveUniqueCertificate uniqueSentence).trans positive_unique_accepted

end Concise.NativeInverseCodes
