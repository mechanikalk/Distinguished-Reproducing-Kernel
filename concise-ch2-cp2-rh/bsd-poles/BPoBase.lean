import BPoParity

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A signed fraction that can be cleared away from n. -/
def BPoClear (Q : X → X → Prop) (e o n x : X) : Prop :=
  ∃ b a, Whole Q e o b ∧ ¬ BPEven Q e o n b ∧ am_mul Q e o b x a ∧ Whole Q e o a

/-- A multiple of r with a multiplier that can be cleared away from n. -/
def BPoMultiple (Q : X → X → Prop) (e o n r x : X) : Prop :=
  ∃ a, BPoClear Q e o n a ∧ am_mul Q e o r a x

/-- A nonzero residue after clearing kx to a signed count. -/
def BPoAt (Q : X → X → Prop) (e o n k x : X) : Prop :=
  ∃ u b a, am_mul Q e o k x u ∧ Whole Q e o b ∧ am_mul Q e o b u a ∧
    Whole Q e o a ∧ ¬ BPEven Q e o n a

def BPoFamily (Q : X → X → Prop) (e o A B n k x : X) : Prop :=
  BULive Q e o A B x ∧ BPoAt Q e o n k x

def BPoPoint (Q : X → X → Prop) (e o A B n : X) : Prop :=
  ∃ x, BPoFamily Q e o A B n n x

#print axioms BPoClear
#print axioms BPoMultiple
#print axioms BPoAt
#print axioms BPoFamily
#print axioms BPoPoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
