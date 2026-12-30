import BCvReturn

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

/-- The greatest count whose square still fits. -/
def BWnRoot (Q : X → X → Prop) (e o n r : X) : Prop :=
  rc_count Q e o r ∧ (∃ q, am_mul Q e o r r q ∧ Within Q e o q n) ∧
    ∀ k q, rc_count Q e o k → am_mul Q e o k k q → Within Q e o q n → Within Q e o k r

/-- Measure the original first sum at the scale n times its square root. -/
def BWnSlope (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧
      ∀ n r u x y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        BWnRoot Q e o n r → BOScan Q e o G o n u → am_mul Q e o m u x →
        am_mul Q e o n r y → Box Q e o x y

/-- At spacing i the first scan ends at the quotient q. -/
def BWnCost (Q : X → X → Prop) (e o n i v : X) : Prop :=
  ∃ q r t, CountDivision Q e o i n q t ∧ BWnRoot Q e o q r ∧ am_mul Q e o q r v

#print axioms BWnRoot
#print axioms BWnSlope
#print axioms BWnCost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
