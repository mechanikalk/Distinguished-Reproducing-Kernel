import BDReturn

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


/-- On the square side write the distance as a²/b² in lowest
    terms. C clears the square root of the original trace. -/
def BHForm (Q : X → X → Prop) (e o q a b A B C : X) : Prop :=
  rc_count Q e o a ∧ rc_count Q e o b ∧ rc_count Q e o C ∧
    ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ CountCoprime Q e o a b ∧
    am_mul Q e o a a A ∧ am_mul Q e o b b B ∧
    ∃ F U V R T H, am_mul Q e o q B F ∧ IntrinsicSum Q F U A ∧ am_mul Q e o U U V ∧
      am_mul Q e o B B R ∧ am_mul Q e o q R T ∧ IntrinsicSum Q V T H ∧ am_mul Q e o C C H

def BHSize (Q : X → X → Prop) (e o n q x C : X) : Prop :=
  ∃ r a b A B, IntrinsicSum Q x n r ∧ am_mul Q e o B r A ∧ BHForm Q e o q a b A B C

/-- Either orientation of the difference of counts. -/
def BHGap (Q : X → X → Prop) (e o x y d : X) : Prop :=
  rc_count Q e o d ∧ (IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x)

/-- The tangent numerator in absolute value. -/
def BHNum (Q : X → X → Prop) (e o k A B N : X) : Prop :=
  ∃ S R T, am_mul Q e o A A S ∧ am_mul Q e o B B R ∧ am_mul Q e o k R T ∧
    BHGap Q e o S T N

/-- A live count clearing any rational signed root of the distance. -/
def BHClear (Q : X → X → Prop) (e o n z d : X) : Prop :=
  rc_count Q e o d ∧ ¬ SameRow Q d o ∧
    ∀ r u, IntrinsicSum Q z n r → ZRational Q e o u → am_mul Q e o u u r →
      ∃ v, am_mul Q e o d u v ∧ Whole Q e o v

#print axioms BHForm
#print axioms BHSize
#print axioms BHGap
#print axioms BHNum
#print axioms BHClear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
