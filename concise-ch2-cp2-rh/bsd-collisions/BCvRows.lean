import BCvInject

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

/-- Read a label of a residue x at the positive scan index x+1. -/
def BCvRow (Q : X → X → Prop) (e o p : X) (C H : X → Prop) : Prop :=
  ∀ i x, rc_count Q e o x → Smaller Q e o x p → IntrinsicSum Q x e i → (C i ↔ H x)

/-- Read a pair of labels on the same p by p grid. -/
def BCvTable (Q : X → X → Prop) (e o p m : X) (C : X → Prop) (R : X → X → Prop) : Prop :=
  ∀ i x y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
    BQCell Q e o p i x y → (C i ↔ R x y)

#print axioms BCvRow
#print axioms BCvTable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
