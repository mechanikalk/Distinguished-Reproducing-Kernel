import NativeJointAdjointCertificate
import NativeJointScalarReflectionSemantics

/-! Exact interpretation of the closed adjoint formula. Its mathematical
entailment is obtained from arbitrary accepted raw proofs in the combined
generic rule system, conditional on an explicit complex scalar interpretation. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointAdjointCertificateMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointAdjointCertificate

def Cube (ops : ScalarOps Scalar) (h : Scalar) : Scalar := ops.mul (ops.mul h h) h
def Kernel (ops : ScalarOps Scalar) (face : Bool) (h : Scalar) : Scalar :=
  if face then Cube ops (ops.add ops.one h)
  else ops.inv (Cube ops (ops.add ops.one (ops.neg h)))
def Overlap (ops : ScalarOps Scalar) (z w : Scalar × Scalar) : Scalar :=
  ops.add (ops.mul z.1 (ops.star w.1)) (ops.mul z.2 (ops.star w.2))
def Apply (ops : ScalarOps Scalar) (a b c d : Scalar) (w : Scalar × Scalar) : Scalar × Scalar :=
  (ops.add (ops.mul a w.1) (ops.mul b w.2),
   ops.add (ops.mul c w.1) (ops.mul d w.2))
def Adjoint (ops : ScalarOps Scalar) (a b c d : Scalar) (z : Scalar × Scalar) : Scalar × Scalar :=
  (ops.add (ops.mul (ops.star a) z.1) (ops.mul (ops.star c) z.2),
   ops.add (ops.mul (ops.star b) z.1) (ops.mul (ops.star d) z.2))
def FullAdjoint (ops : ScalarOps Scalar) : Prop :=
  ∀ (face : Bool) (a b c d : Scalar) (z w : Scalar × Scalar),
    Kernel ops face (Overlap ops z (Apply ops a b c d w)) =
      Kernel ops face (Overlap ops (Adjoint ops a b c d z) w)

def sentenceTyped : TypedFormula [] := (elaborateFormula [] sentence).getD .falsity
theorem sentence_elaborates : elaborateFormula [] sentence = some sentenceTyped := by rfl

theorem sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil sentence ↔ FullAdjoint ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [sentence_elaborates] at hp
    cases hp
    intro face a b c d z w
    exact h ⟨face⟩ a b c d z w
  · intro h
    refine ⟨sentenceTyped, sentence_elaborates, ?_⟩
    intro face a b c d z w
    exact h face.down a b c d z w

theorem rules_sound (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) :
    NativeJointExtensible.RuleSound (Index := Index) ops NativeJointCombinedCore.inferRule :=
  NativeJointRuleUnion.sound ops _ _ (NativeJointScalarReflectionSemantics.ruleSound I)
    (NativeJointRuleUnion.sound ops _ _
      (NativeJointNormalizationInference.inferRule_sound ops)
      (NativeJointComputationInference.inferRule_sound ops))

theorem full_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointCombinedCore.check proof sentence = true) : FullAdjoint ops :=
  (sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops (rules_sound ops I) proof sentence h)

theorem full (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : FullAdjoint ops :=
  full_of_accepted ops I certificate accepted

end Concise.NativeJointAdjointCertificateMeaning
