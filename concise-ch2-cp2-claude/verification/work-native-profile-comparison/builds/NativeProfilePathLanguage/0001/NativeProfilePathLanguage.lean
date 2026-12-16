import NativeLookupSolution

/-! A path through three squared lengths has two reached labels.
The second nonconstant summand is the norm of their geometric product. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite)
open PencilMoves (zero_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u v w j o : X}

/-- The geometric sum 1 + N(u) + N(uv), grouped with the unit on the left. -/
def PathSum (Q : X → X → Prop) (e f u v z : X) :=
  ∃ w a b j, Times Q e f u v w ∧ NormGraph Q e f u a ∧ NormGraph Q e f w b ∧
    Plus Q e f a b j ∧ Plus Q e f e j z

/-- A step from squared length a to b has ratio N(u) for some reached u.
Zero labels are allowed, so the step does not require division by a. -/
def RatioStep (Q : X → X → Prop) (e f i a b : X) :=
  ∃ u x, PointReached Q e f i u ∧ NormGraph Q e f u x ∧ Times Q e f a x b

#print axioms PathSum
#print axioms RatioStep
end Concise.NativeIncidenceDiagram.LocalBook.Profile

