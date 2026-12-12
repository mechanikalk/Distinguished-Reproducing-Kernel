import NativeJointSpecificationStructuralAccepted
import NativeJointBooleanCheckerSoundness
import NativeJointSentence

/-! Independently check explicit raw proof data against the unchanged whole
joint sentence. The emitter supplies data only; it supplies no trusted proof. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointSpecificationCertificate
abbrev RuleCode := NativeJointSpecificationLiteral.RuleCode
abbrev P := NativeJointExtensible.Proof RuleCode
abbrev inferRule := NativeJointRuleUnion.infer
  NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule

def certificate : P := NativeJointSpecificationLiteral.certificate

theorem accepted : NativeJointBooleanChecker.check inferRule certificate
    NativeJointSentence.sentence = true :=
  NativeJointSpecificationStructuralAccepted.boolean_accepted

end Concise.NativeJointSpecificationCertificate
