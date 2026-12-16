import NativeJointOperatorCertificate
import NativeJointCertificateBuilders
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs

/-! The actual additive-operator proof in the existing finite-combined rule
language. A generic tree map injects rule payloads; the resulting complete tree
is checked again. Exact numeral codes use the existing codecs without changing
the execution datum or introducing a rule named after the target proposition. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointOperatorCode
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs

abbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
def inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule
def certificate : Proof RuleCode :=
  NativeJointCertificateBuilders.mapRule Sum.inl NativeJointOperatorCertificate.certificate
def codec := NativeJointRuleCodecs.finiteCombinedCodec
def formulaCode : Nat := encodeFormula NativeJointOperatorCertificate.sentence
def proofCode : Nat := encodeProof codec certificate
def checkCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck codec inferRule

theorem accepted : NativeJointBooleanChecker.check inferRule certificate
    NativeJointOperatorCertificate.sentence = true := by decide

theorem formula_decodes : decodeFormula formulaCode = some NativeJointOperatorCertificate.sentence :=
  decodeFormula_encode NativeJointOperatorCertificate.sentence

theorem proof_decodes : decodeProof codec proofCode = some certificate :=
  decodeProof_encode codec certificate

theorem code_accepted : checkCode proofCode formulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec inferRule certificate
    NativeJointOperatorCertificate.sentence).trans accepted

end Concise.NativeJointOperatorCode
