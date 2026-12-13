import NativeCheckerSolution

/-! The least part of the axis containing the origin and closed under
translation by the unit. Pairing uses a polynomial in these marks.
The comparison signal solves d z = 0 and d t + z = 1 for d = x - y. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

def Mark (Q : X → X → Prop) (e f x : X) :=
  ∀ S : X → Prop, (∀ o, Origin Q o → S o) →
    (∀ a b, S a → Plus Q e f a e b → S b) → S x

def Cell (Q : X → X → Prop) (e f x y z : X) :=
  Mark Q e f x ∧ Mark Q e f y ∧
    ∃ s q r, Plus Q e f x y s ∧ Times Q e f s s q ∧ Plus Q e f q x r ∧ Plus Q e f r e z

def EqualSignal (Q : X → X → Prop) (e f x y z : X) :=
  ∃ d t b o, Origin Q o ∧ Plus Q e f y d x ∧ Times Q e f d z o ∧
    Times Q e f d t b ∧ Plus Q e f b z e

end Concise.NativeIncidenceDiagram.LocalBook.Axis
