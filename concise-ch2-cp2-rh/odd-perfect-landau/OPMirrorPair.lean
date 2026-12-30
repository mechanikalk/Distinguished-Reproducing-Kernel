import OPNineOrFourth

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

/-- If q ≤ y < p and pq = y² + 1, the gaps h = y − q and r = p − y
    have a common quotient k = r − h in the two reflected products. -/
theorem op_mirror_pair (w : rw_marked Q e o f M D P) (hy : rc_count Q e o y)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (pq : am_mul Q e o p q s)
    (yp : Smaller Q e o y p) (qy : Within Q e o q y) :
    ∃ h r k a b u v, rc_count Q e o h ∧ rc_count Q e o r ∧ rc_count Q e o k ∧
      IntrinsicSum Q q h y ∧ IntrinsicSum Q y r p ∧ IntrinsicSum Q h k r ∧
      am_mul Q e o h h a ∧ IntrinsicSum Q a e u ∧ am_mul Q e o q k u ∧
      am_mul Q e o r r b ∧ IntrinsicSum Q b e v ∧ am_mul Q e o p k v := by
  obtain ⟨h,hh,qh⟩ := qy
  obtain ⟨r,hr,_,yr⟩ := yp
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have nq : ¬ SameRow Q q o := fun qo =>
    roc_live w (count_mul w hy hy yy) ce ((am_zero w pq).mpr (.inr qo))
  have qp := aq_comm w pq (cd_axis w hq)
  obtain ⟨a,ha,h2⟩ := cd_mul w hh hh
  obtain ⟨u,ae⟩ := plus a e
  obtain ⟨b,_,r2⟩ := cd_mul w hr hr
  obtain ⟨v,be⟩ := plus b e
  obtain ⟨m,hm'⟩ := plus h y
  have hm := count_add w hh hy hm'
  obtain ⟨i,_,qm⟩ := cd_mul w hq hm
  obtain ⟨f',_,hy'⟩ := cd_mul w hh hy
  obtain ⟨w',_,hq'⟩ := cd_mul w hh hq
  obtain ⟨l,_,yq⟩ := cd_mul w hy hq
  have av := ag_distrib w (an_swap w qh) h2 hq' hy'
  have fl := ag_distrib w (an_swap w qh) (aq_comm w hy' (cd_axis w hy)) yq yy
  have vl := ad_right w group hm' hq' yq (aq_comm w qm (cd_axis w hm))
  have ui := bezout_translate w (az_rotate w av vl fl) (an_swap w ae) (an_swap w ce)
  obtain ⟨k,hk,qk⟩ := cd_diff w hq (rc_succ ha ae) ⟨m,hm,qm⟩ ⟨p,hp,qp⟩ (an_swap w ui)
  obtain ⟨j,mk⟩ := plus m k
  obtain ⟨z,_,qj⟩ := cd_mul w hq (count_add w hm hk mk)
  have jp := (am_cancel w nq qj qp).mpr (group.single (ag_distrib w mk qm qk qj) (an_swap w ui))
  have mp := (ag_rows w am_refl am_refl jp).mp mk
  obtain ⟨d,hk'⟩ := plus h k
  have dr := group.cancel (az_rotate w (an_swap w hm') hk' mp) yr am_refl
  have kr := (ag_rows w am_refl am_refl dr).mp hk'
  obtain ⟨t,rq⟩ := plus r q
  have ky := az_rotate w (an_swap w kr) (an_swap w qh) rq
  obtain ⟨i',_,yr'⟩ := cd_mul w hy hr
  obtain ⟨x,_,py⟩ := cd_mul w hp hy
  obtain ⟨v',_,pr⟩ := cd_mul w hp hr
  have ci := ad_right w group yr yy (aq_comm w yr' (cd_axis w hr)) py
  have ib := ad_right w group yr yr' r2 pr
  obtain ⟨s',_,pt⟩ := cd_mul w hp (count_add w hr hq rq)
  have sv := an_swap w (ag_distrib w rq pr pq pt)
  have xv := raq_medial w ce ib ci (an_swap w be) sv
  obtain ⟨d',_,pk⟩ := cd_mul w hp hk
  have xd := ag_distrib w (an_swap w ky) py pk pt
  exact ⟨h,r,k,a,b,u,v,hh,hr,hk,qh,yr,kr,h2,ae,qk,r2,be,
    am_move w pk am_refl am_refl (group.cancel xd xv am_refl)⟩

#print axioms op_mirror_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
