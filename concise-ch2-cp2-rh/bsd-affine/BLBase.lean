import BKReturn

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

/-- Give the old reading at spacing m the weight read at m. -/
def BLTerm (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (m n v : X) : Prop :=
  ∃ a b, G m a ∧ BKStride Q e o F m n b ∧ am_mul Q e o a b v

/-- At n the weighted sum over the spacings through n must give n. -/
def BLReturn (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) : Prop :=
  ∀ n t, rc_count Q e o n → ¬ SameRow Q n o →
    BOScan Q e o (fun m v => BLTerm Q e o F G m n v) o n t → SameRow Q t n

/-- Fixed endpoint of a weighted spacing, after summing twice. -/
def BLAt (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n m v : X) : Prop :=
  ∃ a b, G m a ∧ BKAt Q e o F n m b ∧ am_mul Q e o a b v

/-- The row which reads a count as itself. -/
def BLIndex (Q : X → X → Prop) (n v : X) : Prop := SameRow Q n v

#print axioms BLTerm
#print axioms BLReturn
#print axioms BLAt
#print axioms BLIndex
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
