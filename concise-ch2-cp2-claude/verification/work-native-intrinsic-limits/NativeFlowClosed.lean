import NativeFlowApproach

/-! Closure under limits of relational drawings. The only parameters
are incidence, a unit and an imaginary mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (Mark)

def At (Q : X → X → Prop) (e i : X) (U : X → X → Prop) (x : X) :=
  Printed Q e i U ∧ FastGraph Q e U ∧ End Q e U x

def GraphThrough (Q : X → X → Prop) (e i : X) (T : X → X → X → Prop) :=
  ∀ {U V W x y z}, At Q e i U x → At Q e i V y → At Q e i W z →
    (∀ j, Mark Q e j → ∃ a b c, U j a ∧ V j b ∧ W j c ∧ T a b c) → T x y z

structure GraphClosed (Q : X → X → Prop) (e i : X) : Prop where
  finish : ∀ {U}, Printed Q e i U → FastGraph Q e U → ∃ x, End Q e U x
  plus : GraphThrough Q e i (Projective.plus Q e)
  times : GraphThrough Q e i (Projective.times Q e)
  star : ∀ {U V x y}, At Q e i U x → At Q e i V y →
    (∀ j, Mark Q e j → ∃ a b, U j a ∧ V j b ∧ Projective.star Q e a b) →
    Projective.star Q e x y

#print axioms GraphClosed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
