import NativeJointCompositionalIdentity

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeJointCompositionalCertificate
open NativeJointSyntax NativeJointElaboration NativeJointSubstitution
open NativeJointStructuralChecker (checkTyped check)
theorem emitted_root_accepted : check inferRule cProof568 NativeJointSentence.sentence = true :=
  NativeJointStructuralComposition.close inferRule NativeJointSentence.sentence cData767 cProof568 (by rfl) cAccepted568
theorem accepted : check inferRule NativeJointSpecificationLiteral.certificate NativeJointSentence.sentence = true := by
  rw [← exact_raw_certificate]
  exact emitted_root_accepted
end Concise.NativeJointCompositionalCertificate
#print axioms Concise.NativeJointCompositionalCertificate.emitted_root_accepted
#print axioms Concise.NativeJointCompositionalCertificate.accepted
