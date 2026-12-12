import NativeJointOperatorCertificate
import NativeJointAdjointCertificateMeaning

/-! Exact interpretation of the closed operator existence certificate.
The operator carrier is a function space on points. The existing scalar
interpretation remains explicit; no scalar-field reconstruction is claimed. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointOperatorMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointOperatorCertificate
open NativeJointQuarterTurnCertificate (pointTy)
universe u
variable {Scalar Index : Type u}

def Full (ops : ScalarOps Scalar) : Prop :=
  ∃ J : Scalar × Scalar → Scalar × Scalar,
    (∀ x, J (J x) = (ops.neg x.1, ops.neg x.2)) ∧
    (∀ x y, J (ops.add x.1 y.1, ops.add x.2 y.2) =
      (ops.add (J x).1 (J y).1, ops.add (J x).2 (J y).2))

def sentenceTyped : TypedFormula [] := (elaborateFormula [] sentence).getD .falsity
theorem sentence_elaborates : elaborateFormula [] sentence = some sentenceTyped := rfl

theorem sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil sentence ↔ Full ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [sentence_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨sentenceTyped, sentence_elaborates, h⟩

theorem exists_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointCombinedCore.check proof sentence = true) : Full ops :=
  (sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops
      (NativeJointAdjointCertificateMeaning.rules_sound ops I) proof sentence h)

theorem exists_operator (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : Full ops :=
  exists_of_accepted ops I certificate accepted

end Concise.NativeJointOperatorMeaning
