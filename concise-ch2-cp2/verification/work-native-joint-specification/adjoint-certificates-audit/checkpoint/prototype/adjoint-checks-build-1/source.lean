import NativeJointAdjointCertificate

/-! Whole-formula rejection for the incorrect ordinary-matrix transfer, plus
focused axiom checks for the actual closed certificate. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointAdjointCertificateChecks
open NativeJointSyntax NativeJointAdjointCertificate

def wrongEquation (face a b c d z w : Term) : Formula :=
  .eq (kernel face (overlap z (applyMatrix a b c d w)))
    (kernel face (overlap (applyMatrix a b c d z) w))
def wrongSentence : Formula :=
  all 0 .boolean (all 1 .scalar (all 2 .scalar (all 3 .scalar (all 4 .scalar
    (all 5 pointTy (all 6 pointTy
      (wrongEquation (.free 0) (.free 1) (.free 2) (.free 3) (.free 4) (.free 5) (.free 6))))))))

theorem missing_adjoint_rejected :
    NativeJointCombinedCore.check certificate wrongSentence = false := by decide

#print axioms Concise.NativeJointAdjointCertificate.accepted
#print axioms Concise.NativeJointAdjointCertificate.sentence_well_formed
#print axioms missing_adjoint_rejected
end Concise.NativeJointAdjointCertificateChecks
