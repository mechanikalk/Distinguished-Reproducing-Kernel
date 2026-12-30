import OPCloseBlock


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


/-- Four successive first contacts always multiply the input
    by more than three. -/
theorem op_close_four {A B C : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (ya : OPShiftEdge Q e o d y A) (ab : OPShiftEdge Q e o d A B)
    (bc : OPShiftEdge Q e o d B C) (cx : OPShiftEdge Q e o d C x)
    (ty : am_mul Q e o t y v) : Smaller Q e o v x := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  refine (op_bound w cx.2.2.2.1.1 (count_mul w ht ya.1 ty)).resolve_left fun xv => ?_
  obtain ⟨F,five⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨a,ha,_,ay⟩ := id ya.2.2.1
  obtain ⟨b,hb,_,ba⟩ := id ab.2.2.1
  obtain ⟨c,hc,_,cb⟩ := id bc.2.2.1
  obtain ⟨g,hg,_,gc⟩ := id cx.2.2.1
  have cv := within_trans w ⟨g,hg,gc⟩ xv
  have bv := within_trans w ⟨c,hc,cb⟩ cv
  have av := within_trans w ⟨b,hb,ba⟩ bv
  obtain ⟨u,_,ta⟩ := cd_mul w ht ab.1
  obtain ⟨z,_,tb⟩ := cd_mul w ht bc.1
  obtain ⟨h,_,tc⟩ := cd_mul w ht cx.1
  have vu := op_within_mul w ht ⟨a,ha,ay⟩ ty ta
  have vz := within_trans w vu (op_within_mul w ht ⟨b,hb,ba⟩ ta tb)
  have vh := within_trans w vz (op_within_mul w ht ⟨c,hc,cb⟩ tb tc)
  obtain ⟨p,r,k,q,s,_,_,m0,m1,a1,b1,_⟩ := op_close_read w two three four five ya ty av
  obtain ⟨_,_,m2,a2,b2⟩ := op_close_next w two three four five m1 ab ta (within_trans w bv vu)
  obtain ⟨_,_,m3,a3,b3⟩ := op_close_next w two three four five m2 bc tb (within_trans w cv vz)
  obtain ⟨_,_,m4,a4,b4⟩ := op_close_next w two three four five m3 cx tc (within_trans w xv vh)
  exact op_close_block w two three four five m0 m1 m2 m3 m4 a1 b1 a2 b2 a3 b3 a4 b4

#print axioms op_close_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
