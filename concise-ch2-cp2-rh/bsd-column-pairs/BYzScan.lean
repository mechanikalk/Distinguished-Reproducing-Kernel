import BYyModel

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

/-- Visit zero first, using the existing positive scan index x+1. -/
def BYzSum (Q : X → X → Prop) (e o p : X) (F : X → X → Prop) (s : X) : Prop :=
  BOScan Q e o (fun i a => ∃ x, IntrinsicSum Q x e i ∧ F x a) o p s

def BYzData (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  (∀ x, rc_count Q e o x → ∃ a, F x a) ∧
  (∀ x a, rc_count Q e o x → F x a → Whole Q e o a) ∧
  ∀ x y a b, rc_count Q e o x → SameRow Q x y → F x a → F y b → SameRow Q a b

/-- In a translated column count the ordinates for y² = a + B. -/
def BYzRoot (Q : X → X → Prop) (e o p a B v : X) : Prop :=
  ∃ (C : X → Prop) (j : X),
    BCvRow Q e o p C (fun y => ∃ t, IntrinsicSum Q a B t ∧ BCvRoot Q e o p y t) ∧
    CountRead Q e o C p v j

def BYzCubic (Q : X → X → Prop) (e o A x a : X) : Prop :=
  ∃ r s, hs_cube Q e o x r ∧ am_mul Q e o A x s ∧ IntrinsicSum Q r s a

def BYzCol (Q : X → X → Prop) (e o A p B x v : X) : Prop :=
  ∃ a, BYzCubic Q e o A x a ∧ BYzRoot Q e o p a B v

def BYzProd (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (x z : X) : Prop :=
  ∃ a b, F x a ∧ G x b ∧ am_mul Q e o a b z

#print axioms BYzSum
#print axioms BYzData
#print axioms BYzRoot
#print axioms BYzCubic
#print axioms BYzCol
#print axioms BYzProd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
