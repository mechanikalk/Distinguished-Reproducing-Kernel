import OPOctLimit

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


/-- At the upper input z = y+h, compare the norm at z with the norm
    at the half-gap. Keep the factor h in both readings. -/
theorem op_spacing_identity (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hy : rc_count Q e o y) (yh : IntrinsicSum Q y h z)
    (zh : IntrinsicSum Q z h l) (hh' : am_mul Q e o h h a)
    (ae : IntrinsicSum Q a e b) (hb : am_mul Q e o h b r)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (ht : am_mul Q e o h y t) (tl : am_mul Q e o t l u) (hs : am_mul Q e o h s v) :
    IntrinsicSum Q r u v := by
  have hz := count_add w hy hh yh
  obtain ⟨g,_,yl⟩ := cd_mul w hy (count_add w hz hh zh)
  have ag := op_gap_difference w hh hy hz (an_swap w yh) zh hh' yl zz
  have bg := bezout_translate w ag (an_swap w ae) (an_swap w ce)
  exact ag_distrib w bg hb (op_reassociate w ht yl tl) hs

/-- For a repeated cofactor q, the lower input bounds q. Thus
    (z+h)q ≤ (z+h)y ≤ z² and the last mark exceeds z+h. -/
theorem op_spacing_high (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hy : rc_count Q e o y) (yh : IntrinsicSum Q y h z)
    (zh : IntrinsicSum Q z h l) (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (hq : rc_count Q e o q) (qy : Within Q e o q y) (hp : rc_count Q e o p)
    (pq : am_mul Q e o p q s) : Smaller Q e o l p := by
  have hz := count_add w hy hh yh
  have hl := count_add w hz hh zh
  obtain ⟨a,ha,sq⟩ := cd_mul w hh hh
  obtain ⟨g,_,yl⟩ := cd_mul w hy hl
  have ag := op_gap_difference w hh hy hz (an_swap w yh) zh sq yl zz
  apply (op_bound w hp hl).resolve_left
  intro pl
  have sc := within_trans w (op_mul_limits w hl hq pl qy pq (aq_comm w yl (cd_axis w hl)))
    (show Within Q e o g c from ⟨a,ha,an_swap w ag⟩)
  exact read_no_back w (show Smaller Q e o c s from ⟨e,count_one w,am_one_live w,ce⟩) sc

#print axioms op_spacing_identity
#print axioms op_spacing_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
