import BFNormScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- For the second reading with r = 2z, the square y = uz
    and the square of z − 3 sum to three times the square of z + 1. -/
theorem bf_norm_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (nr : ¬ SameRow Q r o) (prod : am_mul Q e o r t k) (sq : BPSquare Q e o u)
    (add : IntrinsicSum Q r k v) (gap : IntrinsicSum Q u t v)
    (bad : BFBy Q e o n r) : False := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have aq := ad_axis w qn
  have nh := raq_cross w qn nn qj
  obtain ⟨z,sz,nz⟩ := bad
  obtain ⟨x,y,l,rz,zz,sy,zu,zt,zr,nx⟩ := bf_norm_scale w nr prod sq sz nz nh
  have az := zr_axis w rz
  obtain ⟨c,zk,_⟩ := am_total w az k
  obtain ⟨b,zv,_⟩ := am_total w az v
  have lc := ag_distrib w add zr zk zv
  have yh := ag_distrib w gap zu zt zv
  obtain ⟨p,qr,_⟩ := am_total w aq r
  have hz := am_compose w qn nz qr
  have pp := ag_distrib w ((ri_double w two).mp nh) (aq_comm w hz az) (aq_comm w hz az) zk
  obtain ⟨g,qq,_⟩ := am_total w aq q
  have qh := ag_distrib w en (am_one_right w aq) qn qq
  have one := zr_whole w (.inl (count_one w))
  have rq := zr_add w one (zr_add w one one two) en
  obtain ⟨d,qd⟩ := grp.reversible.onto q z
  have rd := zr_sub w rz rq qd
  obtain ⟨a,dd,_⟩ := am_total w (zr_axis w rd) d
  obtain ⟨_,qz,_⟩ := am_total w aq z
  have dbl := ag_distrib w two (am_one_right w aq) (am_one_right w aq) qn
  obtain ⟨s,xg⟩ := plus x g
  have ap := bf_norm_diff w zz qq qd dd qz (ad_right w grp dbl qz qz hz) xg
  obtain ⟨i,ze⟩ := plus z e
  have ri := zr_add w rz one ze
  obtain ⟨A,ii,_⟩ := am_total w (zr_axis w ri) i
  obtain ⟨m,xe⟩ := plus x e
  have mr := (bs_expand w am_one_left zz am_one_left (an_swap w ze)
    (an_swap w xe) ((ri_double w two).mp nz)).mp ii
  obtain ⟨_,qx,_⟩ := am_total w aq x
  obtain ⟨_,qm,_⟩ := am_total w aq m
  obtain ⟨_,qA,_⟩ := am_total w aq A
  have lx := ad_right w grp (an_swap w en) nx am_one_left qx
  obtain ⟨_,qp⟩ := plus q p
  have row := az_rotate w (ag_distrib w xe qx (am_one_right w aq) qm) qp
    (ag_distrib w mr qm qr qA)
  obtain ⟨_,bs⟩ := plus b s
  obtain ⟨_,cg⟩ := plus c g
  obtain ⟨_,hp⟩ := plus h p
  have left := bp_grid w lc xg bs lx cg
  have right := bp_grid w pp qh cg (an_swap w qp) (an_swap w hp)
  have base := defect_assoc w row right left
  obtain ⟨_,ya⟩ := plus y a
  have eq := grp.cancel (an_swap w base) (an_swap w (bp_grid w yh ap bs ya hp)) am_refl
  obtain ⟨f',rf,ff⟩ := sz
  have live := (ro_rise w (rr_norm w (zr_real w rf) ff) (ro_unit w) ze).2
  exact bf_norm_descent w two en ⟨i,ri,ii⟩
    ⟨o,zr_whole w (.inl (rc_null am_refl)),am_zero_left⟩
    (grp.reversible.toProbeSum.zero (ra_origin w) A).2 sy ⟨d,rd,dd⟩ ya
    (aq_live w ii live live) (am_move w qA am_refl am_refl eq)

#print axioms bf_norm_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
