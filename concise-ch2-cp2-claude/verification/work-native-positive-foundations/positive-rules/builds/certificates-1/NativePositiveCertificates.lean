import NativePositiveCore
import NativeJointConditionalHalving

/-! Actual raw unconditional anisotropy, positive-two and halving certificates
for the new extended rule language. The old conditional proof is reused as data
and the complete mapped tree is checked; no accepted theorem is an inference. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativePositiveCertificates
open NativeJointSyntax NativeJointExtensible NativePositiveCore
abbrev P := Proof ExtendedRuleCode

/-- Both components are obtained from the single norm-sum-zero hypothesis. -/
def anisotropyCertificate : P :=
  .allIntro (.impIntro (.prodExt
    (.eqTrans .zero (.rule (.inr (.normZero 0 (.fst (.bound 0)) (.snd (.bound 0)) true)))
      (.eqSymm .fstPair))
    (.eqTrans .zero (.rule (.inr (.normZero 0 (.fst (.bound 0)) (.snd (.bound 0)) false)))
      (.eqSymm .sndPair))))

def nonzeroTwoCertificate : P := .rule (.inr (.numeralNonzero 2))

def halvingCertificate : P :=
  .impElim NativeJointConditionalHalving.nonzeroTwo
    (embedCombined NativeJointConditionalHalving.certificate) nonzeroTwoCertificate

def anisotropySentence := NativeJointConditionalHalving.anisotropy
def nonzeroTwoSentence := NativeJointConditionalHalving.nonzeroTwo
def halvingSentence := NativeJointHalvingGuardDiagnostic.sentence

theorem anisotropy_accepted : NativeJointBooleanChecker.check extendedInfer
    anisotropyCertificate anisotropySentence = true := by decide

theorem nonzeroTwo_accepted : NativeJointBooleanChecker.check extendedInfer
    nonzeroTwoCertificate nonzeroTwoSentence = true := by decide

theorem halving_accepted : NativeJointBooleanChecker.check extendedInfer
    halvingCertificate halvingSentence = true := by decide

end Concise.NativePositiveCertificates
