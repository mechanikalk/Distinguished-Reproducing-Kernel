import BVReturn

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Reading repeated at the multiples of one positive count. -/
def BKStride (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (m n v : X) : Prop :=
  (∃ d, rc_count Q e o d ∧ am_mul Q e o m d n ∧ F d v) ∨
    (¬ CountDvd Q e o m n ∧ SameRow Q v o)

/-- The same total read at a fixed endpoint while the spacing varies. -/
def BKAt (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n m v : X) : Prop :=
  BOTotal Q e o (BKStride Q e o F m) n v

/-- All double totals through the endpoint are counts. -/
def BKUp (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n : X) : Prop :=
  ∀ i v, rc_count Q e o i → Within Q e o i n → BOTotal Q e o F i v → rc_count Q e o v

#print axioms BKStride
#print axioms BKAt
#print axioms BKUp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
