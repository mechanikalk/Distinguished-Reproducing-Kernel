import NativeJointStructuralScalarCombined
import NativeJointFiniteAdjointCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointStructuralScalarFiniteAdjointBaseline

/-- Matched comparison: same raw proof, target, structural checker and kernel
acceptance method, with the original scalar inference implementation. -/
theorem accepted : NativeJointStructuralChecker.check
    NativeJointStructuralScalarCombined.originalInfer
    NativeJointFiniteAdjointCertificate.certificate
    NativeJointFiniteAdjointCertificate.sentence = true := by
  decide +kernel

end Concise.NativeJointStructuralScalarFiniteAdjointBaseline
