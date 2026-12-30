import RHZonalBands
import RHIndexExchange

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Coefficient vectors have a unique rational value at each index.
    Outside the finite interval no value is inspected. -/
def BasisVector (Q : X → X → Prop) (e o : X) (I : X → Prop) (A : X → X → Prop) :=
  ∀ j, I j → (∃ a, A j a) ∧ (∀ a, A j a → ZRational Q e o a) ∧
    ∀ a b, A j a → A j b → a = b

/-- Evaluation uses powers and summation from the recovered arithmetic. -/
def BasisEval (Q : X → X → Prop) (e o : X) (H : (X → X → Prop) → X → Prop)
    (A : X → X → Prop) (x y : X) :=
  H (fun j z => ∃ a p, A j a ∧ rpow_at Q e o x j p ∧ am_mul Q e o a p z) y

/-- Entry in monomial row j of the band of level n. -/
def BasisEntry (Q : X → X → Prop) (e o n j a : X) :=
  ∃ l, ZLabel Q e o n l ∧ ZCoeff Q e o l j a

/-- The coefficient of degree j after combining bands with weights A. -/
def BasisRead (Q : X → X → Prop) (e o : X) (H : (X → X → Prop) → X → Prop)
    (A : X → X → Prop) (j y : X) :=
  H (fun n z => ∃ a b, A n a ∧ BasisEntry Q e o n j b ∧ am_mul Q e o a b z) y

/-- Polynomial identity, tested coefficient by coefficient. -/
def BasisExpansion (Q : X → X → Prop) (e o : X) (I : X → Prop)
    (H : (X → X → Prop) → X → Prop) (C A : X → X → Prop) :=
  BasisVector Q e o I A ∧ ∀ j, I j → ∀ y, C j y → BasisRead Q e o H A j y

#print axioms BasisVector
#print axioms BasisEval
#print axioms BasisEntry
#print axioms BasisRead
#print axioms BasisExpansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
