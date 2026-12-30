import OPNonaGrowth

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

/-- The two unit classes place the prime above twelve.
    Comparing two and three copies of four gives the required floor. -/
theorem op_nona_floor {E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (dl : am_mul Q e o d l E)
    (hp : CountPrime Q e o p) (pl : CongruentCount Q e o l p e)
    (pt : CongruentCount Q e o t p e) : Within Q e o E p := by
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  obtain ⟨x,_,tl⟩ := cd_mul w (count_prime_three w two three).1 hl
  obtain ⟨r,hr,_,xr⟩ := op_twelve_bound w two three four tl hp pt pl
  exact op_target_bound w hl ⟨e,count_one w,three⟩ dl tl ⟨r,hr,xr⟩

#print axioms op_nona_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
