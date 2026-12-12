import NativeJointSentenceStaged
import NativeJointTypedMeaning

/-! Ordinary semantics of the literal sentence, for arbitrary scalar operations.
This is an interpretation equivalence, and asserts no instance is true. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace Concise.NativeJointGenericSentence
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
universe u
variable {Scalar Index : Type u}
abbrev Point := Carrier Scalar Index NativeJointSentence.pointTy
abbrev Row := Carrier Scalar Index NativeJointSentence.rowTy
abbrev Section := Carrier Scalar Index NativeJointSentence.sectionTy
abbrev Kernel := Carrier Scalar Index NativeJointSentence.kernelTy
abbrev State := Carrier Scalar Index NativeJointSentence.stateTy
abbrev Output := Carrier Scalar Index NativeJointSentence.outputTy

def kernel (ops : ScalarOps Scalar) (face : Bool) (z w : Point (Scalar := Scalar) (Index := Index)) : Scalar :=
  let h := ops.add (ops.mul z.1 (ops.star w.1)) (ops.mul z.2 (ops.star w.2))
  let a := ops.add ops.one h
  let b := ops.add ops.one (ops.neg h)
  if face then ops.mul (ops.mul a a) a else ops.inv (ops.mul (ops.mul b b) b)

def applyReturn (ops : ScalarOps Scalar) (x y z : Point (Scalar := Scalar) (Index := Index)) : Point (Scalar := Scalar) (Index := Index) :=
  let a := ops.add (ops.mul x.1 (ops.star y.1)) (ops.neg (ops.mul y.1 (ops.star x.1)))
  let b := ops.add (ops.mul x.1 (ops.star y.2)) (ops.neg (ops.mul y.1 (ops.star x.2)))
  let c := ops.add (ops.mul x.2 (ops.star y.1)) (ops.neg (ops.mul y.2 (ops.star x.1)))
  let d := ops.add (ops.mul x.2 (ops.star y.2)) (ops.neg (ops.mul y.2 (ops.star x.2)))
  (ops.add (ops.mul (ops.add a (ops.add a d)) z.1) (ops.mul b z.2),
    ops.add (ops.mul c z.1) (ops.mul (ops.add d (ops.add a d)) z.2))

def rowsSection (ops : ScalarOps Scalar) (face : Bool) (rows : List (Row (Scalar := Scalar) (Index := Index))) : Section (Scalar := Scalar) (Index := Index) :=
  fun z => rows.foldr (fun row acc => ops.add (ops.mul row.1 (kernel ops face z row.2)) acc) ops.zero

def movedRowsSection (ops : ScalarOps Scalar) (face : Bool)
    (x y : Point (Scalar := Scalar) (Index := Index)) (rows : List (Row (Scalar := Scalar) (Index := Index))) : Section (Scalar := Scalar) (Index := Index) :=
  fun z => rows.foldr (fun row acc => ops.add (ops.mul row.1 (kernel ops face z (applyReturn ops x y row.2))) acc) ops.zero

def Generated (ops : ScalarOps Scalar) (face : Bool) (s : State (Scalar := Scalar) (Index := Index)) : Prop :=
  ∀ i, ∃ rows, s.2.2.2 i = rowsSection ops face rows

def Admitted (ops : ScalarOps Scalar) (face : Bool) (s : State (Scalar := Scalar) (Index := Index)) : Prop :=
  s.1 = kernel ops face ∧ ops.mul (ops.star s.2.1) s.2.1 = ops.one ∧
    ops.add (ops.mul (ops.star s.2.2.1.1) s.2.2.1.1) (ops.mul (ops.star s.2.2.1.2) s.2.2.1.2) = ops.one

def Companion (ops : ScalarOps Scalar) (s : State (Scalar := Scalar) (Index := Index)) (v : Point (Scalar := Scalar) (Index := Index)) : Prop :=
  ops.add (ops.mul (ops.star s.2.2.1.1) v.1) (ops.mul (ops.star s.2.2.1.2) v.2) = ops.zero ∧
    ops.add (ops.mul s.2.2.1.1 v.2) (ops.neg (ops.mul s.2.2.1.2 v.1)) = s.2.1

def Fields (ops : ScalarOps Scalar) (face : Bool) (s : State (Scalar := Scalar) (Index := Index))
    (y : Output (Scalar := Scalar) (Index := Index)) (v : Point (Scalar := Scalar) (Index := Index)) : Prop :=
  y.1 = (fun z w => s.1 (applyReturn ops s.2.2.1 v z) (applyReturn ops s.2.2.1 v w)) ∧
  y.2.1 = y.1 ∧ y.2.2.1 = s.2.1 ∧ y.2.2.2.1 = applyReturn ops s.2.2.1 v s.2.2.1 ∧
  ∀ i rows, s.2.2.2 i = rowsSection ops face rows → y.2.2.2.2 i = movedRowsSection ops face s.2.2.1 v rows

def Relation (ops : ScalarOps Scalar) (face : Bool) (s : State (Scalar := Scalar) (Index := Index))
    (y : Output (Scalar := Scalar) (Index := Index)) : Prop :=
  Generated ops face y.2 ∧ Admitted ops face s ∧ ∃ v, Companion ops s v ∧ Fields ops face s y v

def Sentence (ops : ScalarOps Scalar) (Index : Type u) : Prop :=
  ∀ (face : ULift.{u} Bool) (s : State (Scalar := Scalar) (Index := Index)),
    Generated ops face.down s ∧ Admitted ops face.down s →
      ∃ y, Relation ops face.down s y ∧ ∀ z, Relation ops face.down s z → z = y

theorem eval_sentence_iff (ops : ScalarOps Scalar) (Index : Type u) :
    evalFormula (Index := Index) ops NativeJointSentenceStaged.sentence .nil ↔ Sentence ops Index := by
  rfl

end Concise.NativeJointGenericSentence
