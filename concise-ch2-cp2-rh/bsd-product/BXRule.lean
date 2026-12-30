import BXProduct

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


/-- Starting at the unit, extend the index by one prime. Only the
    projective count and two previous answers enter the good steps.
    No power decomposition, coefficient bound or order is supplied. -/
def BXRule (Q : X → X → Prop) (e o c : X) (F : X → X → Prop) : Prop :=
  (∀ x y, SameRow Q x e → SameRow Q y e → F x y) ∧
  ∀ p, CountPrime Q e o p →
    (BQCritical Q e o p c → ∀ x u b t, F x u → am_mul Q e o p x b → SameRow Q t o → F b t) ∧
    (¬ BQCritical Q e o p c → ∀ N R T, BQCount Q e o p c N →
      IntrinsicSum Q e p R → IntrinsicSum Q N T R →
      (∀ x u b t, F x u → am_mul Q e o p x b → ¬ CountDvd Q e o p x →
        am_mul Q e o T u t → F b t) ∧
      ∀ x u b v d r s t, F x u → F b v → am_mul Q e o p x b → am_mul Q e o p b d →
        am_mul Q e o p u r → am_mul Q e o T v s → IntrinsicSum Q t r s → F d t)

#print axioms BXRule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
