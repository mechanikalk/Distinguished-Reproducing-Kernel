import BOpReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The same cubic reading as BUError before comparing the ordinate. -/
def BCvValue (Q : X → X → Prop) (e o A B p x t : X) : Prop :=
  ∃ r s u v, hs_cube Q e o x r ∧ am_mul Q e o A x s ∧
    IntrinsicSum Q r s u ∧ IntrinsicSum Q u B v ∧ BVAt Q e o p v t

/-- The other factor of the difference of two cubic readings. -/
def BCvPair (Q : X → X → Prop) (e o A p x y : X) : Prop :=
  ∃ a b c d g h, am_mul Q e o x x a ∧ am_mul Q e o x y b ∧ am_mul Q e o y y c ∧
    IntrinsicSum Q a b d ∧ IntrinsicSum Q d c g ∧ IntrinsicSum Q g A h ∧ BVNull Q e o p h

/-- The existing grid read with the difference factor as test. -/
def BCvHit (Q : X → X → Prop) (e o A p i : X) : Prop :=
  ∃ x y, BQCell Q e o p i x y ∧ BCvPair Q e o A p x y

#print axioms BCvValue
#print axioms BCvPair
#print axioms BCvHit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
