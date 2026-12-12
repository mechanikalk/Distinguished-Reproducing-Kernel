import NativeJointRelationUniquenessCertificate
import NativeJointBooleanChecker

/-! The same existing raw certificate, evaluated by the additive Boolean
checker. Its independent soundness proof is required before using this result
to infer a mathematical sentence. No native evaluation axiom is used. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointBooleanUniquenessCheck

theorem accepted : NativeJointBooleanChecker.check
    NativeJointOutputUniquenessCertificate.inferRule
    NativeJointRelationUniquenessCertificate.certificate
    NativeJointRelationUniquenessCertificate.sentence = true := by decide +kernel

end Concise.NativeJointBooleanUniquenessCheck
