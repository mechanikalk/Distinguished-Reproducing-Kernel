import BPfReturn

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

/-- Bound the first sum of magnitudes by k times the cut, from zero through n. -/
def BFrCap (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n k : X) : Prop :=
  ∀ m x y, rc_count Q e o m → Within Q e o m n →
    BOScan Q e o (BSmSize Q e o G) o m x → am_mul Q e o k m y → Within Q e o x y

/-- A bound for one scan gives a bound for the other with one
    multiplier chosen before either the endpoint or the bound. -/
def BFrControl (Q : X → X → Prop) (e o : X) (R G : X → X → Prop) : Prop :=
  ∃ c, rc_count Q e o c ∧ ¬ SameRow Q c o ∧
    ∀ n k l, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
      am_mul Q e o c k l → BFrCap Q e o R n k → BFrCap Q e o G n l

#print axioms BFrCap
#print axioms BFrControl
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
