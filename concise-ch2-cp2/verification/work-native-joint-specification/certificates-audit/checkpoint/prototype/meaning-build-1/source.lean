import NativeJointCompanionCertificate
import NativeJointScalarReflectionSemantics

/-! Interpretation of the literal closed companion certificate. Generic
interpretation is stated before imposing the explicit complex scalar model. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointCompanionCertificateMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointCompanionCertificate
universe u

def Companion (ops : ScalarOps Scalar) (u : Scalar × Scalar) (delta : Scalar)
    (mu : Scalar × Scalar) : Prop :=
  ops.add (ops.mul (ops.star u.1) mu.1) (ops.mul (ops.star u.2) mu.2) = ops.zero ∧
    ops.add (ops.mul u.1 mu.2) (ops.neg (ops.mul u.2 mu.1)) = delta

def FullCompanion (ops : ScalarOps Scalar) : Prop :=
  ∀ (u : Scalar × Scalar) (delta : Scalar),
    ops.add (ops.mul (ops.star u.1) u.1) (ops.mul (ops.star u.2) u.2) = ops.one →
      ∃ mu : Scalar × Scalar, Companion ops u delta mu ∧
        ∀ nu : Scalar × Scalar, Companion ops u delta nu → nu = mu

def sentenceTyped : TypedFormula [] :=
  (elaborateFormula [] sentence).getD .falsity

theorem sentence_elaborates : elaborateFormula [] sentence = some sentenceTyped := by rfl

theorem sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil sentence ↔ FullCompanion ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [sentence_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨sentenceTyped, sentence_elaborates, h⟩

/-- Arbitrary accepted raw proof, conditional only on the independently proved
model interpretation of the generic scalar inference rule system. -/
theorem full_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P)
    (h : NativeJointExtensible.check NativeJointScalarReflectionCore.inferRule proof sentence = true) :
    FullCompanion ops :=
  (sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointScalarReflectionSemantics.checked_sound I proof sentence h)

theorem full (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : FullCompanion ops :=
  full_of_accepted ops I certificate accepted

end Concise.NativeJointCompanionCertificateMeaning
