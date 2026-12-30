import BLReturn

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

/-- Compare the readings at an input, its two earlier multiples in
    the same column, and the reading after that column is removed. -/
def BEEq (Q : X → X → Prop) (e o p a x y z t : X) : Prop :=
  ∃ l r s, am_mul Q e o p z l ∧ am_mul Q e o a y r ∧
    IntrinsicSum Q x l s ∧ IntrinsicSum Q t r s

def BEFilter (Q : X → X → Prop) (e o p a : X) (F G : X → X → Prop) : Prop :=
  ∀ n x y z t, rc_count Q e o n → ¬ SameRow Q n o →
    F n x → BKStride Q e o F p n y →
    BKStride Q e o (BKStride Q e o F p) p n z → G n t → BEEq Q e o p a x y z t

/-- An integral comparison of a magnified reading with r squares. -/
def BEBox (Q : X → X → Prop) (e o k r n u : X) : Prop :=
  ∃ x d y, am_mul Q e o k u x ∧ am_mul Q e o n n d ∧ am_mul Q e o r d y ∧ Box Q e o x y

#print axioms BEEq
#print axioms BEFilter
#print axioms BEBox
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
