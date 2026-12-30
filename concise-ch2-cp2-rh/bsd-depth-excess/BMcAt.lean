import BMcCompare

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
variable {E₀ : X → Prop}

/-- For t avoiding the original exclusions s, m counts its surviving
    positions. Compare reciprocal sums through x and (t x)². -/
def BMcAt (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (s t m : X) : Prop :=
  ∀ x i n l u v z, rc_count Q e o x → am_mul Q e o t x i → am_mul Q e o i i n →
    rc_count Q e o l → BACovers Q e o n l →
    BOScan Q e o (BNpPart Q e o (BSpRough Q e o s (BAOnes Q e)) l) o x u →
    BOScan Q e o (BNpPart Q e o (BSpRough Q e o s (BSmSize Q e o G)) l) o n v →
    IntrinsicSum Q v v z → BMcCmp Q e o t m u z

#print axioms BMcAt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
