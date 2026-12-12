import NativeJointProofChecker
import NativeJointSentence

/-! A lawless scalar interpretation separates logical soundness from geometric
truth. The operations below are model data, not field operations. Unit phase
and unit direction hold, but their companion equations are inconsistent. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointBooleanCountermodel
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning

def operations : ScalarOps Bool where
  zero := false
  one := true
  neg := id
  add := Bool.or
  mul := Bool.and
  inv := id
  star := id

def phaseUnit (w : Bool) : Prop := operations.mul (operations.star w) w = operations.one

def directionUnit (u : Bool × Bool) : Prop :=
  operations.add (operations.mul (operations.star u.1) u.1)
    (operations.mul (operations.star u.2) u.2) = operations.one

def companionSystem (u : Bool × Bool) (w : Bool) (v : Bool × Bool) : Prop :=
  operations.add (operations.mul (operations.star u.1) v.1)
    (operations.mul (operations.star u.2) v.2) = operations.zero ∧
  operations.add (operations.mul u.1 v.2)
    (operations.neg (operations.mul u.2 v.1)) = w

theorem phase_unit : phaseUnit true := rfl

theorem direction_unit : directionUnit (true, true) := rfl

theorem no_companion : ¬ ∃ v, companionSystem (true, true) true v := by
  intro ⟨⟨a, b⟩, h⟩
  cases a <;> cases b <;> simp [companionSystem, operations] at h

/-- The exact star/multiply/add/negate companion equations in the intrinsic
syntax, specialized only to the two unit coordinates and phase one. -/
def companionFormula : TypedFormula [] :=
  .ex (.prod .scalar .scalar) <|
    .conj
      (.eq (.add (.mul (.star .one) (.fst (.bound .zero)))
        (.mul (.star .one) (.snd (.bound .zero)))) .zero)
      (.eq (.add (.mul .one (.snd (.bound .zero)))
        (.neg (.mul .one (.fst (.bound .zero))))) .one)

theorem companion_formula_false :
    ¬ evalFormula (Index := PEmpty) operations companionFormula .nil := no_companion

theorem companion_elaborates :
    elaborateFormula [] (eraseFormula companionFormula) = some companionFormula := by decide

theorem raw_companion_false :
    ¬ RawHolds (Index := PEmpty) operations .nil (eraseFormula companionFormula) := by
  intro ⟨p, hp, h⟩
  rw [companion_elaborates] at hp
  cases Option.some.inj hp
  exact companion_formula_false h

theorem no_checked_companion (p : NativeJointProofChecker.Proof) :
    NativeJointProofChecker.check p (eraseFormula companionFormula) ≠ true := by
  intro h
  exact raw_companion_false (NativeJointProofChecker.check_sound operations p _ h)

/-- The actual closed raw joint sentence elaborates to this intrinsic formula. -/
def sentenceTyped : TypedFormula [] :=
  (elaborateFormula [] NativeJointSentence.sentence).getD .falsity

theorem sentence_elaborates :
    elaborateFormula [] NativeJointSentence.sentence = some sentenceTyped := by decide

/-- An actual raw-state value; its empty index carrier makes finite generation
vacuous, while its compact kernel, phase and direction satisfy admission. -/
def source : Carrier Bool PEmpty NativeJointSentence.stateTy :=
  (fun _ _ => true, true, (true, true), fun i => PEmpty.elim i)

theorem sentence_typed_false :
    ¬ evalFormula (Index := PEmpty) operations sentenceTyped .nil := by
  intro h
  have hs := h (ULift.up true) source
  have ho := hs ⟨(by intro i; exact PEmpty.elim i), ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨y, hy, _⟩ := ho
  obtain ⟨v, hv, _⟩ := hy.2.2
  exact no_companion ⟨v, hv⟩

theorem raw_sentence_false :
    ¬ RawHolds (Index := PEmpty) operations .nil NativeJointSentence.sentence := by
  intro ⟨p, hp, h⟩
  rw [sentence_elaborates] at hp
  cases Option.some.inj hp
  exact sentence_typed_false h

theorem no_checked_sentence (p : NativeJointProofChecker.Proof) :
    NativeJointProofChecker.check p NativeJointSentence.sentence ≠ true := by
  intro h
  exact raw_sentence_false (NativeJointProofChecker.check_sound operations p _ h)

end Concise.NativeJointBooleanCountermodel
