import NativeJointConditionalHalving
import NativeJointAdjointCertificateMeaning
import NativeJointQuarterTurnMeaning

/-! Exact meaning of the native conditional halving certificate. Geometric
anisotropy and a nonzero diagonal remain antecedents. This module supplies no
unconditional native proof of either antecedent and changes no inference rule. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointConditionalHalvingMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointConditionalHalving
universe u
variable {Scalar Index : Type u}

def Halving (ops : ScalarOps Scalar) : Prop :=
  ∃ H : Scalar × Scalar → Scalar × Scalar,
    (∀ x y, H (ops.add x.1 y.1, ops.add x.2 y.2) =
      (ops.add (H x).1 (H y).1, ops.add (H x).2 (H y).2)) ∧
    (∀ x, (ops.add (H x).1 (H x).1, ops.add (H x).2 (H x).2) = x) ∧
    (∀ x, H (NativeJointQuarterTurnMeaning.QuarterTurn ops ops.one x) =
      NativeJointQuarterTurnMeaning.QuarterTurn ops ops.one (H x))

def Anisotropic (ops : ScalarOps Scalar) : Prop :=
  ∀ x : Scalar × Scalar,
    ops.add (ops.mul (ops.star x.1) x.1) (ops.mul (ops.star x.2) x.2) = ops.zero →
      x = (ops.zero, ops.zero)

def DiagonalNonzero (ops : ScalarOps Scalar) : Prop :=
  (ops.one, ops.one) ≠ (ops.zero, ops.zero)

def Full (ops : ScalarOps Scalar) : Prop :=
  Anisotropic ops → DiagonalNonzero ops → Halving ops

def sentenceTyped : TypedFormula [] := (elaborateFormula [] geometricSentence).getD .falsity
theorem sentence_elaborates : elaborateFormula [] geometricSentence = some sentenceTyped := rfl

theorem sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil geometricSentence ↔ Full ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [sentence_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨sentenceTyped, sentence_elaborates, h⟩

theorem full_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointCombinedCore.check proof geometricSentence = true) : Full ops :=
  (sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops
      (NativeJointAdjointCertificateMeaning.rules_sound ops I) proof geometricSentence h)

theorem conditional_halving (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : Full ops :=
  full_of_accepted ops I geometricCertificate geometric_accepted

end Concise.NativeJointConditionalHalvingMeaning
