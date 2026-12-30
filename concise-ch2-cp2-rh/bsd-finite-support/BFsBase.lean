import BNpReturn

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

/-- Which original indices are retained. -/
def BFsKeep (Q : X → X → Prop) (o : X) (C : X → Prop)
    (F : X → X → Prop) (n x : X) : Prop :=
  (C n ∧ F n x) ∨ (¬ C n ∧ SameRow Q x o)

/-- A test on positive count rows, with no new choice of representatives. -/
def BFsTest (Q : X → X → Prop) (e o : X) (C : X → Prop) : Prop :=
  (∀ n, rc_count Q e o n → ¬ SameRow Q n o → C n ∨ ¬ C n) ∧
  ∀ n m, rc_count Q e o n → ¬ SameRow Q n o → SameRow Q n m → (C n ↔ C m)

/-- A prime direction in which retaining a row is independent of the exponent. -/
def BFsStable (Q : X → X → Prop) (e o p : X) (C : X → Prop) : Prop :=
  ∀ n m, rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o p n m → (C n ↔ C m)

/-- All exponents are allowed on the primes dividing t. -/
def BFsInside (Q : X → X → Prop) (e o t n : X) : Prop :=
  ∀ p, CountPrime Q e o p → CountDvd Q e o p n → CountDvd Q e o p t

#print axioms BFsKeep
#print axioms BFsTest
#print axioms BFsStable
#print axioms BFsInside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
