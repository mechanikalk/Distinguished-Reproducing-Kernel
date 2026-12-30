import BTMultiply

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- In the first p steps read each square remainder once per input.
    In the next p steps multiply each square by x before reading. -/
def BTLabel (Q : X → X → Prop) (e o p x t k : X) : Prop :=
  ∃ r b, rc_count Q e o r ∧ Smaller Q e o r p ∧ am_mul Q e o r r b ∧
    ((IntrinsicSum Q r e t ∧ CongruentCount Q e o p b k) ∨
      ∃ m c, IntrinsicSum Q p r m ∧ IntrinsicSum Q m e t ∧
        am_mul Q e o x b c ∧ CongruentCount Q e o p c k)

#print axioms BTLabel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
