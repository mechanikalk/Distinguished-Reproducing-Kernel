import BGbFar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i k l q r s t u v x y : X}
variable {A B J K N Z : X}

/-- The two errors have opposite centers. Clearing the sum at b costs
    at most two triangles and the correction for changing l to k. -/
theorem bgb_cost (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hx : Whole Q e o x) (hy : Whole Q e o y)
    (hk : rc_count Q e o k) (hl : rc_count Q e o l) (hd : rc_count Q e o d)
    (hq : rc_count Q e o q) (hK : rc_count Q e o K) (hJ : rc_count Q e o J)
    (dN : IntrinsicSum Q d l N) (db : IntrinsicSum Q d k b)
    (Nq : am_mul Q e o N q u) (bq : am_mul Q e o b q v)
    (xy : IntrinsicSum Q x y Z) (ux : am_mul Q e o u x A) (vy : am_mul Q e o v y B)
    (ac : IntrinsicSum Q a c A) (Bc : IntrinsicSum Q B c r)
    (at' : Box Q e o a t) (rt : Box Q e o r t)
    (Kt : am_mul Q e o K t s) (xs : Box Q e o x s)
    (lk : IntrinsicSum Q l k h) (hK' : am_mul Q e o h K g)
    (ge : IntrinsicSum Q g e i) (ie : IntrinsicSum Q i e J)
    (nq : ¬ SameRow Q q o) :
    ∀ z Y, am_mul Q e o b Z z → am_mul Q e o J t Y → Box Q e o z Y := by
  intro z Y bz Jt
  have grp := an_group w
  have hb := count_add w hd hk db
  have hz := whole_mul w (.inl hb) (whole_add w hx hy xy) bz
  have hY := count_mul w hJ ht Jt
  have hs := count_mul w hK ht Kt
  have hg := count_mul w (count_add w hl hk lk) hK hK'
  obtain ⟨W,NW⟩ := grp.reversible.onto N b
  have Wh := bq_box_diff w (be_self w hk) (be_self w hl)
    (az_difference w NW db dN) (an_swap w lk)
  have rq := cd_axis w hq
  obtain ⟨U,qx,_⟩ := am_total w rq x
  obtain ⟨V,vx,_⟩ := am_total w (ad_axis w vy) x
  obtain ⟨E,WE,_⟩ := am_total w (am_star_axis w (whole_real w (be_integer w Wh))) U
  obtain ⟨R,qz,_⟩ := am_total w rq z
  have AE := ad_right w grp NW (bhc_assoc w Nq qx ux) WE (bhc_assoc w bq qx vx)
  have VB := ag_distrib w xy vx vy (am_compose w (aq_comm w bq rq) bz qz)
  obtain ⟨L,AB⟩ := grp.reversible.toProbeSum.total A B
  have ar := az_rotate w ac (an_swap w Bc) AB
  have EL := az_rotate w (an_swap w AE) AB VB
  obtain ⟨T,_,qt⟩ := cd_mul w hq ht
  obtain ⟨S,_,qs⟩ := cd_mul w hq hs
  obtain ⟨G,hG,gt⟩ := cd_mul w hg ht
  obtain ⟨I,hI,it⟩ := cd_mul w (rc_succ hg ge) ht
  obtain ⟨H,_,qG⟩ := cd_mul w hq hG
  obtain ⟨O,_,qI⟩ := cd_mul w hq hI
  obtain ⟨Y',_,qY⟩ := cd_mul w hq hY
  have EH := bq_box_mul w Wh (bq_box_mul w (be_self w hq) xs qx qs) WE
    (packet_commute w qs (bhc_assoc w hK' Kt gt) qG)
  have HT := ag_distrib w (ad_right w grp ge gt am_one_left it) qG qt qI
  have OT := ag_distrib w (ad_right w grp ie it am_one_left Jt) qI qt qY
  have tT := be_mono w ht (be_pos w hq nq) (am_one_right w (cd_axis w ht))
    (aq_comm w qt (cd_axis w ht))
  obtain ⟨T',TT⟩ := grp.reversible.toProbeSum.total T T
  have LT := be_plus w (be_extent w tT at') (be_extent w tT rt) ar TT
  exact be_drop w hq nq hY hz qz qY (be_plus w EH LT EL (az_rotate w HT TT OT))

#print axioms bgb_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
