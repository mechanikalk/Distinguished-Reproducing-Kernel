import BUReturn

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- A difference becomes a whole multiple of p after clearing by a
    count that p misses. -/
def BVNull (Q : X → X → Prop) (e o p z : X) : Prop :=
  ∃ d b k, rc_count Q e o d ∧ ¬ CountDvd Q e o p d ∧ Whole Q e o b ∧
    am_mul Q e o d z k ∧ am_mul Q e o p b k

/-- The second coordinate represents the first at the prime. -/
def BVAt (Q : X → X → Prop) (e o p x a : X) : Prop :=
  ∃ z, IntrinsicSum Q a z x ∧ BVNull Q e o p z

#print axioms BVNull
#print axioms BVAt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
