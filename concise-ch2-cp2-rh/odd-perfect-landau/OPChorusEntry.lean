import OPChorusJoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A first mark and its repeated cofactor on one common scan.
    The square of the mark and the square of the product of T marks
    both recognize the same row of the shifted product. -/
def OPChorusEntry (Q : X → X → Prop) (e o d b T A C j L z V v p q : X) : Prop :=
  OPNestRead Q e o d b p q ∧ Smaller Q e o v p ∧ OPSpaceAt Q e o d b A C p q ∧
    OPResidueBand Q e o L q ∧
    ∃ S P' Y, OPRowProduct Q e o S T P' ∧
      (∀ r, S r → OPNestRead Q e o d b r q ∧ Smaller Q e o v r) ∧
      am_mul Q e o P' P' Y ∧ (CountDvd Q e o Y V ↔ SameRow Q q e) ∧
      (∃ s G W, am_mul Q e o z q s ∧ IntrinsicSum Q s d G ∧ OPBatch Q e o G o j W ∧
        CountDvd Q e o Y W) ∧
      (∀ t s G W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
        IntrinsicSum Q s d G → OPBatch Q e o G o j W → (CountDvd Q e o Y W ↔ SameRow Q t q)) ∧
      ∀ h, am_mul Q e o p p h → (CountDvd Q e o h V ↔ SameRow Q q e) ∧
        ∀ t s G W, rc_count Q e o t → Within Q e o t L → am_mul Q e o z t s →
          IntrinsicSum Q s d G → OPBatch Q e o G o j W → (CountDvd Q e o h W ↔ SameRow Q t q)

#print axioms OPChorusEntry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
