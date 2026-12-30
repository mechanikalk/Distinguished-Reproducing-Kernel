import BTReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop}
variable {e o q a d c A J r s t : X}
variable {L R : X → Prop}

/-- A live distance attained on the original cubic. -/
def BOLeft (Q : X → X → Prop) (e o d c r : X) : Prop :=
  ¬ SameRow Q r o ∧ ∃ x U, BJPoint Q e o c x U ∧ IntrinsicSum Q x d r

/-- A live position of either sign on the companion cubic. -/
def BORight (Q : X → X → Prop) (e o A J r : X) : Prop :=
  ¬ SameRow Q r o ∧ ∃ B, BZDual Q e o A J r B

/-- A new position must fail the current test on its own side. -/
def BOChoice (Q : X → X → Prop) (e o d c A J : X) (L R : X → Prop) : Prop :=
  (∃ r, BOLeft Q e o d c r ∧ ¬ L r) ∨ ∃ r, BORight Q e o A J r ∧ ¬ R r

/-- Start with the two anchor tests. Each step admits one new factor
    on one side and keeps the opposite test unchanged. -/
def BOChain (Q : X → X → Prop) (e o q a d c A J s : X) (L R : X → Prop) : Prop :=
  ∀ C : X → (X → Prop) → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → C i (BNBase Q e o q) (BNBase Q e o a)) →
    (∀ i j F G r, C i F G → IntrinsicSum Q i e j → BOLeft Q e o d c r →
      ¬ F r → C j (BNLift Q e o F r) G) →
    (∀ i j F G r, C i F G → IntrinsicSum Q i e j → BORight Q e o A J r →
      ¬ G r → C j F (BNLift Q e o G r)) →
    C s L R

def BOIndependent (Q : X → X → Prop) (e o q a d c A J s : X) : Prop :=
  ∃ L R, BOChain Q e o q a d c A J s L R

theorem bo_chain_start (so : SameRow Q s o) :
    BOChain Q e o q a d c A J s (BNBase Q e o q) (BNBase Q e o a) :=
  fun _ start _ _ => start s so

theorem bo_left (old : BOChain Q e o q a d c A J s L R)
    (st : IntrinsicSum Q s e t) (hit : BOLeft Q e o d c r) (miss : ¬ L r) :
    BOChain Q e o q a d c A J t (BNLift Q e o L r) R :=
  fun C start left right => left s t L R r (old C start left right) st hit miss

theorem bo_right (old : BOChain Q e o q a d c A J s L R)
    (st : IntrinsicSum Q s e t) (hit : BORight Q e o A J r) (miss : ¬ R r) :
    BOChain Q e o q a d c A J t L (BNLift Q e o R r) :=
  fun C start left right => right s t L R r (old C start left right) st hit miss

#print axioms BOLeft
#print axioms BORight
#print axioms BOChoice
#print axioms BOChain
#print axioms BOIndependent
#print axioms bo_chain_start
#print axioms bo_left
#print axioms bo_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
