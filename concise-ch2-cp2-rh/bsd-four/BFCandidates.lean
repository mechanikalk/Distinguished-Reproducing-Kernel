import BSReturn
import CountBezout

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


/-- A product of a specified row and a rational square. -/
def BFBy (Q : X → X → Prop) (e o d r : X) : Prop :=
  ∃ z, BPSquare Q e o z ∧ am_mul Q e o d z r

/-- The four candidates before the existing descent at three is applied. -/
def BFCandidates (Q : X → X → Prop) (e o n q h r : X) : Prop :=
  BPSquare Q e o r ∨ BFBy Q e o n r ∨ BFBy Q e o q r ∨ BFBy Q e o h r

/-- The two readings with common product k. The first uses an anchor
    chord. The second comes from returning the trace root with both signs. -/
def BFTest (Q : X → X → Prop) (h k r t u : X) : Prop :=
  (∃ v, IntrinsicSum Q r t v ∧ IntrinsicSum Q u h v) ∨
  (∃ v, IntrinsicSum Q r k v ∧ IntrinsicSum Q u t v)

#print axioms BFBy
#print axioms BFCandidates
#print axioms BFTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
