import AbcSliceLaws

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

/-- Both summands are obtained by the same number of iterations of
    multiplication. The bases range over the recovered counting rows. -/
def AbcRaisedPair (Q : X → X → Prop) (e o d x y : X) : Prop :=
  ∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧
    rpow_at Q e o a d x ∧ rpow_at Q e o b d y

def AbcRaisedUniform (Q : X → X → Prop) (e o d : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ h, rc_count Q e o h ∧ ¬ SameRow Q h o ∧
      ∀ x y z m s, AbcPoint Q e o x y z m s → AbcRaisedPair Q e o d x y →
        AbcEstimate Q e o z s k h

#print axioms AbcRaisedPair
#print axioms AbcRaisedUniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
