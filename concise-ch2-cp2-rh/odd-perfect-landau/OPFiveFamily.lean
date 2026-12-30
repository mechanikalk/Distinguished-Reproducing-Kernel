import OPFiveBalance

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


/-- Every odd multiplier divisible by five with an odd five
    exponent, or with the next count divisible by three or five,
    has a prime divisor congruent to one modulo five. -/
theorem op_five_family {F H L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (pa : CountDvd Q e o p a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (free : ¬ CountDvd Q e o p m) (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v)
    (va : am_mul Q e o v a u) (fv : CountDvd Q e o F v)
    (tv : CountMultiplicity Q e o F v H) (he : IntrinsicSum Q H e L)
    (caseH : (¬ CountDvd Q e o d H) ∨ CountDvd Q e o t L ∨ CountDvd Q e o F L) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q v ∧ CongruentCount Q e o F q e := by
  rcases op_five_balance w two three four five read odd perfect hp pow pa base am free hv ov
      va fv tv with hit|⟨pl,_,tm,dh,_⟩
  · exact hit
  rcases caseH.resolve_left (fun miss => miss dh) with tl|fl
  · exact op_five_thirty_length w two three four five hp pl pow base hv va tm he tl
  exact op_five_eleven_length w two three four five hp pl pow base hv va tm he fl

#print axioms op_five_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
