import BYzModel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

/-- A cubic evaluated by three repetitions of multiplication
    at the same abscissa followed by addition of the next entry. -/
def BZaEval (Q : X → X → Prop) (e o a b c d i v : X) : Prop :=
  ∃ l m n r s, am_mul Q e o a i l ∧ IntrinsicSum Q l b m ∧ am_mul Q e o m i n ∧
    IntrinsicSum Q n c r ∧ am_mul Q e o r i s ∧ IntrinsicSum Q s d v

/-- The displacement of the number of ordinates from one. -/
def BZaSign (Q : X → X → Prop) (e o p t v : X) : Prop :=
  ∃ r, BYzRoot Q e o p o t r ∧ IntrinsicSum Q r v e

def BZaCell (Q : X → X → Prop) (e o p a b c d i v : X) : Prop :=
  ∃ t, BZaEval Q e o a b c d i t ∧ BZaSign Q e o p t v

#print axioms BZaEval
#print axioms BZaSign
#print axioms BZaCell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
