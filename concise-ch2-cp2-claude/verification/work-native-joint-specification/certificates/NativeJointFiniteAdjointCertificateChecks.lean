import NativeJointFiniteAdjointCertificate

/-! The universal row-equality premise must be supplied by a checked proof;
finite sum congruence cannot silently certify the geometric identity. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointFiniteAdjointCertificateChecks
open NativeJointSyntax NativeJointExtensible NativeJointFiniteAdjointCertificate

def missingPointwiseStep : P :=
  match fusion with
  | .eq _ (.sum _ fusedBody) =>
      .eqTrans (.sum (.bound 0) fusedBody)
        (.rule (.inr (.sumMap rowTy (.bound 0) rowMap leftBody)))
        (.impElim (.all rowTy (.eq fusedBody rightBody))
          (.rule (.inr (.sumCongruence rowTy (.bound 0) fusedBody rightBody)))
          (.allIntro .eqRefl))
  | _ => .truth
def missingPointwise : P :=
  .allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro missingPointwiseStep))))))

theorem missing_pointwise_rejected : check inferRule missingPointwise sentence = false := by decide

#print axioms Concise.NativeJointFiniteAdjointCertificate.accepted
#print axioms Concise.NativeJointFiniteAdjointCertificate.sentence_well_formed
#print axioms missing_pointwise_rejected
end Concise.NativeJointFiniteAdjointCertificateChecks
