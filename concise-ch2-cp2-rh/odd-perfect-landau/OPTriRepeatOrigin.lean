import OPTriSplit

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

/-- At base three, write y m = 9v for the removed full power y.
    Since 3y returns to one, 3³v agrees with m modulo r. The
    periods of m and v therefore give a period of y missing h. -/
theorem op_tri_origin {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (hh : CountPrime Q e o h) (miss : ¬ CountDvd Q e o h t)
    (tt : am_mul Q e o t t N) (hv : rc_count Q e o v) (tv : am_mul Q e o N v x)
    (full : rpow_at Q e o t j y) (power : DivisorRead Q e o y c b)
    (rb : CountDvd Q e o r b) (je : IntrinsicSum Q j e h)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x)
    (right : OPFreePeriod Q e o h r v) (back : OPFreePeriod Q e o h r m) :
    OPFreePeriod Q e o h r y := by
  have ht := count_prime_three w two three
  have hN := count_mul w ht.1 ht.1 tt
  have hy := (count_read_counts w power.2).1
  obtain ⟨u,_,ty⟩ := cd_mul w ht.1 hy
  have ue := (op_power_hit w ht hr full power ty je).1.mpr (.inr rb)
  obtain ⟨s,hs,tn⟩ := cd_mul w ht.1 hN
  obtain ⟨p,_,tx⟩ := cd_mul w ht.1 (count_mul w hy hm ym)
  have sv := am_compose w tn tv tx
  have pm := residue_mul_right w hr.1 hr.2.1 ue hm (am_compose w ty ym tx) am_one_left
  obtain ⟨l,a,hl,sl,ae⟩ := op_repeat_mixed_factor w hr hh hs hv sv pm back right
  have cube := rpow_succ (rpow_succ (rpow_one w (cd_axis w ht.1)) two tt) three tn
  obtain ⟨i,_,tl⟩ := cd_mul w ht.1 (rpow_count sl)
  have hi : ¬ CountDvd Q e o h i := fun hit =>
    (count_euclid w hh ht.1 (rpow_count sl) tl hit).elim miss hl
  obtain ⟨z,yi,ze⟩ := op_period_swap w hr.1 hr.2.1 full (op_iterated_power w cube sl tl) ae
  exact ⟨i,z,hi,yi,ze⟩

#print axioms op_tri_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
