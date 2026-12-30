import BFrStride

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

/-- Linear bound on first sums between two cutoffs. -/
def BFrBand (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (b n k : X) : Prop :=
  ∀ m x y, rc_count Q e o m → Within Q e o b m → Within Q e o m n →
    BOScan Q e o (BSmSize Q e o G) o m x → am_mul Q e o k m y → Within Q e o x y

/-- The multiplier is fixed before the lower cutoff. The output
    starts later, still with no change to the final endpoint. -/
def BFrTail (Q : X → X → Prop) (e o : X) (R G : X → X → Prop) : Prop :=
  ∃ c, rc_count Q e o c ∧ ¬ SameRow Q c o ∧
    ∀ b, rc_count Q e o b → ∃ a, rc_count Q e o a ∧
    ∀ n k l, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
      am_mul Q e o c k l → BFrBand Q e o R b n k → BFrBand Q e o G a n l

#print axioms BFrBand
#print axioms BFrTail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
