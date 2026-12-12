import NativeJointFiniteAdjointCertificate
import NativeJointAdjointCertificateMeaning

/-! Full literal finite-list meaning of the encoded adjoint certificate. The
same arbitrary coefficients and point rows appear on both sides; the left
side evaluates the mapped list before summation. No quotient by presentations
or finite-support assumption is hidden in this statement. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointFiniteAdjointCertificateMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointFiniteAdjointCertificate
open NativeJointAdjointCertificateMeaning

def FullFiniteAdjoint (ops : ScalarOps Scalar) : Prop :=
  ∀ (face : Bool) (a b c d : Scalar) (z : Scalar × Scalar)
      (rows : List (Scalar × (Scalar × Scalar))),
    (rows.map (fun r => (r.1, Apply ops a b c d r.2))).foldr
      (fun r acc => ops.add (ops.mul r.1 (Kernel ops face (Overlap ops z r.2))) acc) ops.zero =
    rows.foldr (fun r acc => ops.add
      (ops.mul r.1 (Kernel ops face (Overlap ops (Adjoint ops a b c d z) r.2))) acc) ops.zero

def sentenceTyped : TypedFormula [] := (elaborateFormula [] sentence).getD .falsity
theorem sentence_elaborates : elaborateFormula [] sentence = some sentenceTyped := by rfl

theorem sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil sentence ↔ FullFiniteAdjoint ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [sentence_elaborates] at hp
    cases hp
    intro face a b c d z rows
    exact h ⟨face⟩ a b c d z rows
  · intro h
    refine ⟨sentenceTyped, sentence_elaborates, ?_⟩
    intro face a b c d z rows
    exact h face.down a b c d z rows

theorem rules_sound (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) :
    NativeJointExtensible.RuleSound (Index := Index) ops inferRule :=
  NativeJointRuleUnion.sound ops _ _
    (NativeJointAdjointCertificateMeaning.rules_sound ops I)
    (NativeJointFiniteInference.inferRule_sound ops)

theorem full_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointExtensible.check inferRule proof sentence = true) :
    FullFiniteAdjoint ops :=
  (sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops (rules_sound ops I) proof sentence h)

theorem full (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : FullFiniteAdjoint ops :=
  full_of_accepted ops I certificate accepted

end Concise.NativeJointFiniteAdjointCertificateMeaning
