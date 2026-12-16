import NativeJointReflectionCertificate
import NativeJointCertificateBuilders
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs

/-! The actual quarter-turn/reflection proof in the existing finite-combined rule
language. A generic tree map injects rule payloads; the resulting complete tree
is checked again. Exact numeral codes use the existing codecs without changing
the execution datum or introducing a rule named after the target proposition. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointReflectionCode
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs

abbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
def inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule
def certificate : Proof RuleCode :=
  NativeJointCertificateBuilders.mapRule Sum.inl NativeJointReflectionCertificate.certificate
def codec := NativeJointRuleCodecs.finiteCombinedCodec
def formulaCode : Nat := encodeFormula NativeJointReflectionCertificate.sentence
def proofCode : Nat := encodeProof codec certificate
def checkCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck codec inferRule

theorem accepted : NativeJointBooleanChecker.check inferRule certificate
    NativeJointReflectionCertificate.sentence = true := by decide

theorem formula_decodes : decodeFormula formulaCode = some NativeJointReflectionCertificate.sentence :=
  decodeFormula_encode NativeJointReflectionCertificate.sentence

theorem proof_decodes : decodeProof codec proofCode = some certificate :=
  decodeProof_encode codec certificate

theorem code_accepted : checkCode proofCode formulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec inferRule certificate
    NativeJointReflectionCertificate.sentence).trans accepted

end Concise.NativeJointReflectionCode
