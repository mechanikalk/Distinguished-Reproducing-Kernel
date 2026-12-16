import NativeJointComplexRules
import NativeJointFiniteAdjointCertificateMeaning

/-! The actual lifted complex interpretation of the complete finite-row raw
certificate. This retains the specified complex scalar model explicitly. -/
noncomputable section
namespace Concise.NativeJointFiniteAdjointCertificateComplex
open NativeJointSentenceMeaning NativeJointFiniteAdjointCertificateMeaning
universe u

theorem lifted_full : FullFiniteAdjoint (Scalar := LiftedScalar.{u}) complexOps :=
  full complexOps NativeJointComplexRules.interpretation

end Concise.NativeJointFiniteAdjointCertificateComplex
