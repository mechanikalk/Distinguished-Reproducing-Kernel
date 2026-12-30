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
variable {F G R : X → X → Prop} {A B h g : X}

/-- Compare the change of the first sum with the length of the window
    times its last endpoint. The threshold is independent of the start
    and covers all partial windows up to the chosen length. -/
def BWnShift (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ c, rc_count Q e o c ∧ ∀ z l n j t a b u x y, rc_count Q e o z →
      rc_count Q e o l → Within Q e o c l → IntrinsicSum Q z l n →
      rc_count Q e o j → Within Q e o j l → IntrinsicSum Q z j t →
      BOScan Q e o G o z a → BOScan Q e o G o t b → IntrinsicSum Q a u b →
      am_mul Q e o m u x → am_mul Q e o l n y → Box Q e o x y

#print axioms BWnShift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
