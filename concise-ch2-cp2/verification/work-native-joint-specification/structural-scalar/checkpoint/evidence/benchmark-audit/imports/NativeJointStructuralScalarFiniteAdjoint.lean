import NativeJointStructuralScalarCombined
import NativeJointFiniteAdjointCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointStructuralScalarFiniteAdjoint

/-- The original raw finite-adjoint proof data are checked directly. This proof
does not invoke any pre-existing acceptance or semantic theorem. -/
theorem accepted : NativeJointStructuralChecker.check
    NativeJointStructuralScalarCombined.inferRule
    NativeJointFiniteAdjointCertificate.certificate
    NativeJointFiniteAdjointCertificate.sentence = true := by
  decide +kernel

end Concise.NativeJointStructuralScalarFiniteAdjoint
