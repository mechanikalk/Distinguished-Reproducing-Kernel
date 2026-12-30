import BSlReturn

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

/-- The coefficient of a whole prime power fits the index itself. -/
def BGrPower (Q : X → X → Prop) (e o p : X) (G : X → X → Prop) : Prop :=
  ∀ k d x, rpow_at Q e o p k d → G d x → Box Q e o x d

/-- Adjacent powers of opposite signs with a lower bound on the ratio
    of their magnitudes. Either orientation is allowed at each pair. -/
def BGrAlt (Q : X → X → Prop) (e o p s : X) (G : X → X → Prop) : Prop :=
  ∀ k d b x y, rpow_at Q e o p k d → am_mul Q e o p d b → G d x → G b y →
    ∃ u v z, rc_count Q e o u ∧ rc_count Q e o v ∧
      Within Q e o u d ∧ Within Q e o v b ∧ am_mul Q e o s u z ∧ Within Q e o z v ∧
      ((SameRow Q x u ∧ IntrinsicSum Q v y o) ∨ (IntrinsicSum Q u x o ∧ SameRow Q y v))

#print axioms BGrPower
#print axioms BGrAlt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
