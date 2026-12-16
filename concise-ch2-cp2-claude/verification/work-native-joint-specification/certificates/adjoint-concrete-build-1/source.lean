import NativeJointComplexRules
import NativeJointAdjointCertificateMeaning

/-! The actual complex instance of the checked both-face adjoint certificate.
No unitarity assumption or excluded denominator is needed. -/
noncomputable section
namespace Concise.NativeJointAdjointCertificateComplex
open NativeJointSentenceMeaning NativeJointAdjointCertificateMeaning
universe u

theorem lifted_full : FullAdjoint (Scalar := LiftedScalar.{u}) complexOps :=
  full complexOps NativeJointComplexRules.interpretation

def complexKernel (face : Bool) (h : ℂ) : ℂ :=
  if face then ((1+h)*(1+h))*(1+h)
  else (((1+(-h))*(1+(-h)))*(1+(-h)))⁻¹

theorem complex_full (face : Bool) (a b c d : ℂ) (z w : ℂ × ℂ) :
    complexKernel face (z.1 * star (a*w.1+b*w.2) + z.2 * star (c*w.1+d*w.2)) =
      complexKernel face ((star a*z.1+star c*z.2)*star w.1 +
        (star b*z.1+star d*z.2)*star w.2) := by
  have h := lifted_full.{0} face (ULift.up a) (ULift.up b) (ULift.up c) (ULift.up d)
    (ULift.up z.1, ULift.up z.2) (ULift.up w.1, ULift.up w.2)
  cases face <;> exact congrArg ULift.down h

end Concise.NativeJointAdjointCertificateComplex
