import NativeJointNontriviality
import NativeJointConditionalHalvingMeaning

/-! Exact semantics of the new native premise reduction. Soundness still uses
the existing complex interpretation; no primitive nonzero-point existence or
anisotropy theorem is assumed to have been discharged by this bridge. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointNontrivialityMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointNontriviality
universe u
variable {Scalar Index : Type u}

def NonzeroPoint (ops : ScalarOps Scalar) : Prop :=
  ∃ x : Scalar × Scalar, x ≠ (ops.zero, ops.zero)
def UnitNonzero (ops : ScalarOps Scalar) : Prop := ops.one ≠ ops.zero
def Full (ops : ScalarOps Scalar) : Prop :=
  NativeJointConditionalHalvingMeaning.Anisotropic ops → NonzeroPoint ops →
    NativeJointConditionalHalvingMeaning.Halving ops

def unitTyped : TypedFormula [] := (elaborateFormula [] unitSentence).getD .falsity
def diagonalTyped : TypedFormula [] := (elaborateFormula [] diagonalSentence).getD .falsity
def sentenceTyped : TypedFormula [] := (elaborateFormula [] sentence).getD .falsity
theorem unit_elaborates : elaborateFormula [] unitSentence = some unitTyped := rfl
theorem diagonal_elaborates : elaborateFormula [] diagonalSentence = some diagonalTyped := rfl
theorem sentence_elaborates : elaborateFormula [] sentence = some sentenceTyped := rfl

theorem unit_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil unitSentence ↔ (NonzeroPoint ops → UnitNonzero ops) := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [unit_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨unitTyped, unit_elaborates, h⟩

theorem diagonal_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil diagonalSentence ↔
      (NonzeroPoint ops → NativeJointConditionalHalvingMeaning.DiagonalNonzero ops) := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [diagonal_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨diagonalTyped, diagonal_elaborates, h⟩

theorem sentence_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil sentence ↔ Full ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [sentence_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨sentenceTyped, sentence_elaborates, h⟩

theorem nonzero_point_implies_unit (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) :
    NonzeroPoint ops → UnitNonzero ops :=
  (unit_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops
      (NativeJointAdjointCertificateMeaning.rules_sound ops I) unitCertificate unitSentence unit_accepted)

theorem nonzero_point_implies_diagonal (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) :
    NonzeroPoint ops → NativeJointConditionalHalvingMeaning.DiagonalNonzero ops :=
  (diagonal_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops
      (NativeJointAdjointCertificateMeaning.rules_sound ops I) diagonalCertificate diagonalSentence diagonal_accepted)

theorem full_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointCombinedCore.check proof sentence = true) : Full ops :=
  (sentence_meaning (Index := PEmpty) ops).mp
    (NativeJointExtensible.check_sound ops
      (NativeJointAdjointCertificateMeaning.rules_sound ops I) proof sentence h)

theorem conditional_halving (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) : Full ops :=
  full_of_accepted ops I certificate accepted

#print axioms unit_elaborates
#print axioms diagonal_elaborates
#print axioms sentence_elaborates
#print axioms unit_meaning
#print axioms diagonal_meaning
#print axioms sentence_meaning
#print axioms nonzero_point_implies_unit
#print axioms nonzero_point_implies_diagonal
#print axioms full_of_accepted
#print axioms conditional_halving
end Concise.NativeJointNontrivialityMeaning
