import BWIntercept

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The square of the slope difference is the third distance.
    Here the signed difference b has already been measured. -/
theorem bw_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (xr : IntrinsicSum Q x d R)
    (sum : IntrinsicSum Q R S H) (va : IntrinsicSum Q V A H)
    (mm : am_mul Q e o m m V) (mp : IntrinsicSum Q m h p)
    (mh : am_mul Q e o m h g) (gg : IntrinsicSum Q g g b) (sb : IntrinsicSum Q S b R)
    (hh : am_mul Q e o h h r) (pp : am_mul Q e o p p t)
    (xx : IntrinsicSum Q x x l) :
    IntrinsicSum Q l z t ↔ IntrinsicSum Q z d r := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨B,Vb⟩ := plus V b
  obtain ⟨_,RR⟩ := plus R R
  have BA := bp_swap w va (defect_assoc w sum sb RR) Vb
  obtain ⟨_,dd⟩ := plus d d
  have ddd := ad_right w grp en am_one_left ((ri_double w two).mpr dd) qd
  have Bd := az_difference w (an_swap w BA) (an_swap w (bp_grid w xr xr RR xx dd))
    (an_swap w ddd)
  obtain ⟨_,mp',_⟩ := am_total w (ad_axis w mm) p
  obtain ⟨_,hp,_⟩ := am_total w (ad_axis w hh) p
  have first := ag_distrib w mp mm mh mp'
  have second := ag_distrib w mp (aq_comm w mh (ad_axis w hh)) hh hp
  have Br := defect_assoc w (defect_assoc w first gg Vb) second (ad_right w grp mp mp' hp pp)
  exact ⟨fun lz => az_difference w lz Br Bd,fun zd =>
    defect_assoc w Bd (an_swap w zd) Br⟩

/-- If the first measured output is (V,B), the second slope is
    twice the difference between the tangent and chord slopes. -/
theorem bw_turn (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (xr : IntrinsicSum Q x d R) (rs : am_mul Q e o R S J)
    (nr : ¬ SameRow Q R o) (sum : IntrinsicSum Q R S H)
    (va : IntrinsicSum Q V A H) (mm : am_mul Q e o m m V)
    (mr : am_mul Q e o m R U) (sb : IntrinsicSum Q S b R)
    (mb : am_mul Q e o m b B) (nv : ¬ SameRow Q V o)
    (mv : am_mul Q e o v V B) (vv : am_mul Q e o v v T)
    (hit : BPContact Q e o p x U) (pp : am_mul Q e o p p t)
    (xx : IntrinsicSum Q x x l) (zd : IntrinsicSum Q z d r) (jr : am_mul Q e o j r T) :
    IntrinsicSum Q l z t := by
  have grp := an_group w
  obtain ⟨h,mp⟩ := grp.reversible.onto m p
  have ah := az_diff_axis w (ad_axis w mm) (ad_axis w pp) mp
  obtain ⟨g,mh,_⟩ := am_total w (ad_axis w mm) h
  obtain ⟨_,gg⟩ := grp.reversible.toProbeSum.total g g
  have back := bw_intercept w two en qd Ad xr rs nr sum va mm mr hit mp mh gg
  have gb := (ag_rows w am_refl am_refl (grp.cancel back sb am_refl)).mp gg
  obtain ⟨a,na,_⟩ := am_total w (ad_axis w nn) h
  obtain ⟨_,ma,_⟩ := am_total w (ad_axis w mm) a
  have mab := am_move w ma am_refl am_refl
    (grp.single (ag_distrib w ((ri_double w two).mp na) mh mh ma) gb)
  have Va := am_compose w mm mab mb
  have av := ho_cancel w nv (aq_comm w Va (am_closed w na ah)) mv
  obtain ⟨s,hh,_⟩ := am_total w ah h
  obtain ⟨_,js,_⟩ := am_total w (ad_axis w jr) s
  have sr := (am_cancel w (aq_live w nn (ri_two_live w two) (ri_two_live w two)) js jr).mpr
    (am_congr w (aq_quad w nn hh na na js) vv av av)
  exact (bw_square w two en qd xr sum va mm mp mh gb sb
    (am_move w hh am_refl am_refl sr) pp xx).mpr zd

#print axioms bw_square
#print axioms bw_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
