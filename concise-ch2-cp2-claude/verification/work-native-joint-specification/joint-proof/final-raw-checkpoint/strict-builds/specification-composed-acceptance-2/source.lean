import NativeJointCompositionalAccepted
import NativeJointStructuralCheckerCorrect
import NativeJointSentence

/-! Kernel acceptance of the same literal proof and unchanged joint sentence.
The compositional proof preserves the exact checker, rules and raw certificate;
its independent root identity and closing stages are both kernel checked. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointSpecificationStructuralAccepted
abbrev inferRule := NativeJointRuleUnion.infer
  NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule

theorem accepted : NativeJointStructuralChecker.check inferRule
    NativeJointSpecificationLiteral.certificate NativeJointSentence.sentence = true :=
  NativeJointCompositionalCertificate.accepted

theorem boolean_accepted : NativeJointBooleanChecker.check inferRule
    NativeJointSpecificationLiteral.certificate NativeJointSentence.sentence = true :=
  (NativeJointStructuralChecker.check_eq_boolean inferRule
    NativeJointSpecificationLiteral.certificate NativeJointSentence.sentence).symm.trans accepted

end Concise.NativeJointSpecificationStructuralAccepted
