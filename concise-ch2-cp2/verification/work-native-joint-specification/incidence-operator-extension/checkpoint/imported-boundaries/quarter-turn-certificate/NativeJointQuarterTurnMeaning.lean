import NativeJointQuarterTurnCertificate
import NativeJointAdjointCertificateMeaning

/-! Exact generic meanings of the literal quarter-turn certificates. The
existing complex interpretation remains an explicit hypothesis. These are
additive point operations; no scalar element i or primitive scalar foundation
is constructed by interpreting this certificate. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointQuarterTurnMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointQuarterTurnCertificate
universe u
variable {Scalar Index : Type u}

def QuarterTurn (ops : ScalarOps Scalar) (delta : Scalar) (x : Scalar × Scalar) : Scalar × Scalar :=
  (ops.neg (ops.mul delta (ops.star x.2)), ops.mul delta (ops.star x.1))
def PointNeg (ops : ScalarOps Scalar) (x : Scalar × Scalar) : Scalar × Scalar :=
  (ops.neg x.1, ops.neg x.2)
def PointAdd (ops : ScalarOps Scalar) (x y : Scalar × Scalar) : Scalar × Scalar :=
  (ops.add x.1 y.1, ops.add x.2 y.2)

def FullQuarterTurn (ops : ScalarOps Scalar) : Prop :=
  ∀ (delta : Scalar) (x : Scalar × Scalar), ops.mul delta (ops.star delta) = ops.one →
    QuarterTurn ops delta (QuarterTurn ops delta x) = PointNeg ops x
def FullAdditive (ops : ScalarOps Scalar) : Prop :=
  ∀ (delta : Scalar) (x y : Scalar × Scalar),
    QuarterTurn ops delta (PointAdd ops x y) =
      PointAdd ops (QuarterTurn ops delta x) (QuarterTurn ops delta y)

def sentenceTyped : TypedFormula [] := (elaborateFormula [] sentence).getD .falsity
def addSentenceTyped : TypedFormula [] := (elaborateFormula [] addSentence).getD .falsity
theorem sentence_elaborates : elaborateFormula [] sentence = some sentenceTyped := rfl
theorem add_sentence_elaborates : elaborateFormula [] addSentence = some addSentenceTyped := rfl

theorem sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil sentence ↔ FullQuarterTurn ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [sentence_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨sentenceTyped, sentence_elaborates, h⟩

theorem add_sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil addSentence ↔ FullAdditive ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [add_sentence_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨addSentenceTyped, add_sentence_elaborates, h⟩

theorem square_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointCombinedCore.check proof sentence = true) :
    FullQuarterTurn ops :=
  (sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops
      (NativeJointAdjointCertificateMeaning.rules_sound ops I) proof sentence h)

theorem additive_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointCombinedCore.check proof addSentence = true) :
    FullAdditive ops :=
  (add_sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops
      (NativeJointAdjointCertificateMeaning.rules_sound ops I) proof addSentence h)

theorem square (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : FullQuarterTurn ops :=
  square_of_accepted ops I certificate accepted

theorem additive (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : FullAdditive ops :=
  additive_of_accepted ops I addCertificate add_accepted

end Concise.NativeJointQuarterTurnMeaning
