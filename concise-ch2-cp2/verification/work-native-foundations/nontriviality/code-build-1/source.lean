import NativeJointNontriviality
import NativeJointCertificateBuilders
import NativeJointRuleCodecs
import NativeJointBooleanProofCodecs

/-! Exact native formula/proof codes for anisotropy -> nonzero-point existence
-> halving. The mapped full tree is checked again in the unchanged calculus. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointNontrivialityCode
open NativeJointSyntax NativeJointExtensible NativeJointCodecs NativeJointExtendedCodecs

abbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
def inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule
def certificate : Proof RuleCode :=
  NativeJointCertificateBuilders.mapRule Sum.inl NativeJointNontriviality.certificate
def codec := NativeJointRuleCodecs.finiteCombinedCodec
def formulaCode : Nat := encodeFormula NativeJointNontriviality.sentence
def proofCode : Nat := encodeProof codec certificate
def checkCode : Nat → Nat → Bool := NativeJointBooleanProofCodecs.rawCheck codec inferRule

theorem accepted : NativeJointBooleanChecker.check inferRule certificate
    NativeJointNontriviality.sentence = true := by decide
theorem formula_decodes : decodeFormula formulaCode = some NativeJointNontriviality.sentence :=
  decodeFormula_encode NativeJointNontriviality.sentence
theorem proof_decodes : decodeProof codec proofCode = some certificate := decodeProof_encode codec certificate
theorem code_accepted : checkCode proofCode formulaCode = true :=
  (NativeJointBooleanProofCodecs.rawCheck_encode codec inferRule certificate
    NativeJointNontriviality.sentence).trans accepted

#print axioms accepted
#print axioms formula_decodes
#print axioms proof_decodes
#print axioms code_accepted
end Concise.NativeJointNontrivialityCode
