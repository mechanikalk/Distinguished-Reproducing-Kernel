import OPContactWindow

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

/-- Group the two mixed terms in (a+h)² as a single product
    of a with the double of h. -/
theorem op_fifth_plus_square (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hh : rc_count Q e o h)
    (ah : IntrinsicSum Q a h u) (dbl : IntrinsicSum Q h h r)
    (aa : am_mul Q e o a a c) (sq : am_mul Q e o h h i)
    (ar : am_mul Q e o a r z) (zi : IntrinsicSum Q z i k)
    (uu : am_mul Q e o u u v) : IntrinsicSum Q c k v := by
  have hu := count_add w ha hh ah
  obtain ⟨m,_,prod⟩ := cd_mul w ha hh
  obtain ⟨p,_,au⟩ := cd_mul w ha hu
  obtain ⟨q,_,hq⟩ := cd_mul w hh hu
  have cm := ag_distrib w ah aa prod au
  have mi := ag_distrib w ah (aq_comm w prod (cd_axis w hh)) sq hq
  have mm := ag_distrib w dbl prod prod ar
  have pq := ad_right w (an_group w) ah au hq uu
  exact az_rotate w cm (az_rotate w mm mi zi) pq

/-- For x = 2h+1 at least five, the square of h+1 strictly
    exceeds x+1. The gap would vanish at x = 3. -/
theorem op_fifth_plus_high {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (fx : Within Q e o F x) (hh : rc_count Q e o h)
    (dh : am_mul Q e o d h r) (rx : IntrinsicSum Q r e x)
    (he : IntrinsicSum Q h e s) (xe : IntrinsicSum Q x e n)
    (sq : am_mul Q e o s s v) : IntrinsicSum Q s s n ∧ Smaller Q e o n v := by
  have one := count_one w
  have hd := rc_succ one two
  have hs := rc_succ hh he
  have lr := (op_shift w (an_swap w five) (an_swap w rx)).mp fx
  have low := op_limit_cancel w hd (roc_live w one two) hd hh (op_four w two three four) dh lr
  have ds := op_limit_strict w hd hs low ⟨e,one,am_one_live w,he⟩
  have ss := raq_medial w ((ri_double w two).mp dh) two he he (az_rotate w rx two xe)
  exact ⟨ss,op_growth_three_scale w hs (roc_live w hh he) ds
    (aq_comm w ((ri_double w two).mpr ss) (cd_axis w hs)) sq⟩

#print axioms op_fifth_plus_square
#print axioms op_fifth_plus_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
