import BGeReturn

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

/-- Two different count multiples with the same center and the same
    error bound put the scaled whole reading in twice that bound. -/
theorem bgb_gap (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hm : rc_count Q e o m) (_hm0 : ¬ SameRow Q m o) (hx : Whole Q e o x)
    (ax : am_mul Q e o a x r) (bx : am_mul Q e o b x s)
    (zu : IntrinsicSum Q z u r) (zv : IntrinsicSum Q z v s)
    (mu : am_mul Q e o m u l) (mv : am_mul Q e o m v k)
    (lu : Box Q e o l t) (kv : Box Q e o k t)
    (tt : IntrinsicSum Q t t q) (ht : rc_count Q e o t) (different : ¬ SameRow Q a b) :
    ∀ y, am_mul Q e o m x y → Box Q e o y q := by
  intro y my
  have hy := whole_mul w (.inl hm) hx my
  have hq := count_add w ht ht tt
  obtain ⟨c,mz,_⟩ := am_total w (cd_axis w hm) z
  obtain ⟨i,mr,_⟩ := am_total w (cd_axis w hm) r
  obtain ⟨j,ms,_⟩ := am_total w (cd_axis w hm) s
  have ay := packet_commute w my ax mr
  have by' := packet_commute w my bx ms
  have cl := ag_distrib w zu mz mu mr
  have ck := ag_distrib w zv mz mv ms
  obtain ⟨d,hd,order⟩ := rc_distance w ha hb
  obtain ⟨g,dy,_⟩ := am_total w (cd_axis w hd) y
  have nd : ¬ SameRow Q d o := by
    intro zero
    rcases order with ad|bd
    · exact different ((rc_add_zero w zero).mp ad)
    exact different (am_rev ((rc_add_zero w zero).mp bd))
  obtain ⟨h,_,dq⟩ := cd_mul w hd hq
  have qh := be_mono w hq (be_pos w hd nd) (am_one_right w (cd_axis w hq))
    (aq_comm w dq (cd_axis w hq))
  refine be_drop w hd nd hq hy dy dq (be_extent w qh ?_)
  rcases order with ad|bd
  · exact bq_box_diff w kv lu (az_difference w (ad_right w (an_group w) ad ay dy by') ck cl) tt
  exact bq_box_diff w lu kv (az_difference w (ad_right w (an_group w) bd by' dy ay) cl ck) tt

#print axioms bgb_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
