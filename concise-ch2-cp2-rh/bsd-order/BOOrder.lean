import BOAdvance
import BOBound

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
variable {A B E F J N R S T U V W Y Z : X}

/-- The measurements and equivalences supplied for every member.
    Each occurrence of BOClaim below is in an equivalence between
    problems. Neither side of that equivalence is assumed. -/
def BOOrder (Q : X → X → Prop) (e o n q a j k d c u A J : X) : Prop :=
  BOArithmetic Q e o n q a d c A J ∧ BOBound Q e o q a d c A J ∧
  BOReading Q e o n q d c ∧
  (BOIndependent Q e o q a d c A J e ↔ BOEscape Q e o n j k d c u A J) ∧
  (∀ r s, BOLeft Q e o d c r → ¬ BNBase Q e o q r → BORight Q e o A J s →
    ¬ BNBase Q e o a s → BOIndependent Q e o q a d c A J n) ∧
  (BOClaim Q e o q a d c A J ↔ BORuleClaim Q e o q a d c A J) ∧
  (BOClaim Q e o q a d c A J ↔ BOStepClaim Q e o q a d c A J)

theorem bo_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qa : IntrinsicSum Q q a o) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) (jf : IntrinsicSum Q J F o)
    (counts : BYCounts Q e o i n q d c)
    (arith : BWArithmetic Q e o n q a j k d c u A J E F)
    (triple : BWTriple Q e o q d c W j k A J)
    (points : BTPoints Q e o n q j k d c W u A J) :
    BOOrder Q e o n q a j k d c u A J := by
  have laws : BOArithmetic Q e o n q a d c A J := bo_arithmetic w two en qa hd
  have reading := bo_reading w two counts
  have bound := bo_bound w hd nd (count_prime_three w two (an_swap w en)) qa qd Ad jf
    laws arith points
  exact ⟨laws,bound,reading,bo_escape laws arith triple,fun _ _ => bo_both w two,
    bo_present w counts.2.1 reading,bo_step w counts.2.1 reading⟩

#print axioms BOOrder
#print axioms bo_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
