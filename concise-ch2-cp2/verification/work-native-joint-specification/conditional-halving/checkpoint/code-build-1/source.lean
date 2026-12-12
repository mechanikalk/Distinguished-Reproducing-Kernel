import NativeJointConditionalHalving
import NativeJointCertificateBuilders
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs

/-! Exact codes for the actual conditional geometric-halving proof under the
unchanged finite-combined calculus. Both anisotropy and diagonal nonzero remain
antecedents in the encoded formula. Rule payloads are mapped by Sum.inl and the
complete tree is checked again; no premise is supplied as an imported rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointConditionalHalvingCode
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs

abbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
def inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule
def certificate : Proof RuleCode :=
  NativeJointCertificateBuilders.mapRule Sum.inl NativeJointConditionalHalving.geometricCertificate
def codec := NativeJointRuleCodecs.finiteCombinedCodec
def formulaCode : Nat := encodeFormula NativeJointConditionalHalving.geometricSentence
def proofCode : Nat := encodeProof codec certificate
def checkCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck codec inferRule

theorem accepted : NativeJointBooleanChecker.check inferRule certificate
    NativeJointConditionalHalving.geometricSentence = true := by decide

theorem formula_decodes : decodeFormula formulaCode = some NativeJointConditionalHalving.geometricSentence :=
  decodeFormula_encode NativeJointConditionalHalving.geometricSentence

theorem proof_decodes : decodeProof codec proofCode = some certificate :=
  decodeProof_encode codec certificate

theorem code_accepted : checkCode proofCode formulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec inferRule certificate
    NativeJointConditionalHalving.geometricSentence).trans accepted

end Concise.NativeJointConditionalHalvingCode
