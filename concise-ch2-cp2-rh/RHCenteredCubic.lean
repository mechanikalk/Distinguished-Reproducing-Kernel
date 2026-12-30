import RHGramExpansion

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
variable {g h : X}

/-- The determinant of hI minus the zero-diagonal matrix with columns
    (0,x,u), (y,0,z), (v,t,0). Each negation uses the recovered sum. -/
def CenteredDet (Q : X → X → Prop) (e o x u y z v t h d : X) :=
  ∃ x' u' y' z' v' t',
    IntrinsicSum Q x x' o ∧ IntrinsicSum Q u u' o ∧
    IntrinsicSum Q y y' o ∧ IntrinsicSum Q z z' o ∧
    IntrinsicSum Q v v' o ∧ IntrinsicSum Q t t' o ∧
    hp_det Q e o (h,x',u') (y',h,z') (v',t',h) d

/-- The polynomial value d solves h(a+b+c)+d+(r+s)=h³.
    There is no matrix or determinant in the scalar test. -/
def RankCubic (Q : X → X → Prop) (e o a b c r s h d : X) :=
  ∃ g m k i j l p,
    IntrinsicSum Q a b g ∧ IntrinsicSum Q c g m ∧ IntrinsicSum Q r s k ∧
    am_mul Q e o h m i ∧ am_mul Q e o h h j ∧ am_mul Q e o h j l ∧
    IntrinsicSum Q i d p ∧ IntrinsicSum Q p k l

/-- Expand directly at an arbitrary common diagonal. In particular no
    cancellation at the center or choice of a polynomial variable is needed. -/
theorem diagonal_cubic (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o (h,x,u) (y,h,z) (v,t,h) d)
    (xy : am_mul Q e o x y a) (zt : am_mul Q e o z t b) (vu : am_mul Q e o v u c)
    (xz : am_mul Q e o x z i) (iv : am_mul Q e o i v r)
    (uy : am_mul Q e o u y j) (jt : am_mul Q e o j t s) :
    ∃ g m k i j l p,
      IntrinsicSum Q a b g ∧ IntrinsicSum Q c g m ∧ IntrinsicSum Q r s k ∧
      am_mul Q e o h m i ∧ am_mul Q e o h h j ∧ am_mul Q e o h j l ∧
      IntrinsicSum Q i d p ∧ IntrinsicSum Q l k p := by
  obtain ⟨ha,hb,hc,T,ab,l,m,n,q,vl,tm,hn,mn,lq⟩ := det
  obtain ⟨_,_,xz',uh,one⟩ := ab.1
  obtain ⟨_,_,uy',hz,two⟩ := ab.2.1
  obtain ⟨h2,_,hh,xy',three⟩ := ab.2.2
  have rh : Aligned Q e h := ha.1
  have move {a b c x y : X} (ha : am_mul Q e o h a x)
      (ba : am_mul Q e o b a c) (hc : am_mul Q e o h c y) : am_mul Q e o b x y := by
    obtain ⟨_,bx,_⟩ := am_total w (ad_axis w ba) x
    exact am_move w bx am_refl am_refl (az_actions w (ap_star_add w) ha bx ba hc)
  have p1 := (ag_rows w am_refl am_refl (am_congr w xz' xz am_refl am_refl)).mp one
  have p2 := (ag_rows w am_refl am_refl (am_congr w uy' uy am_refl am_refl)).mp two
  have p3 := (ag_rows w (am_congr w xy' xy am_refl am_refl) am_refl am_refl).mp three
  obtain ⟨_,ha',_⟩ := am_total w rh a
  obtain ⟨_,hb',_⟩ := am_total w rh b
  obtain ⟨_,hc',_⟩ := am_total w rh c
  obtain ⟨h3,cube,_⟩ := am_total w rh h2
  have cl := ag_distrib w p1 (move (aq_comm w uh rh) vu hc') vl (aq_comm w iv hc.1)
  have bm := ag_distrib w p2 (move hz (aq_comm w zt hc.2.1) hb') tm (aq_comm w jt hc.2.1)
  have an := ag_distrib w p3 ha' hn cube
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,sum⟩ := add a b
  obtain ⟨u,cg⟩ := add c g
  obtain ⟨k,rs⟩ := add r s
  obtain ⟨_,hg,_⟩ := am_total w rh g
  obtain ⟨v,hu,_⟩ := am_total w rh u
  obtain ⟨j',se⟩ := add s h3
  obtain ⟨p,rj⟩ := add r j'
  have gq := raq_medial w bm an (an_swap w (ag_distrib w sum ha' hb' hg)) mn se
  exact ⟨g,u,k,v,h2,h3,p,sum,cg,rs,hu,hh,cube,
    raq_medial w cl gq (ag_distrib w cg hc' hg hu) lq rj,
    az_rotate w (an_swap w se) (an_swap w rs) (an_swap w rj)⟩

/-- Negating the six entries preserves each opposite pair product and
    negates each oriented three-edge product. -/
theorem centered_cubic (w : rw_marked Q e o f M D P)
    (det : CenteredDet Q e o x u y z v t h d)
    (xy : am_mul Q e o x y a) (zt : am_mul Q e o z t b) (vu : am_mul Q e o v u c)
    (xz : am_mul Q e o x z i) (iv : am_mul Q e o i v r)
    (uy : am_mul Q e o u y j) (jt : am_mul Q e o j t s) :
    RankCubic Q e o a b c r s h d := by
  obtain ⟨x',u',y',z',v',t',xx,uu,yy,zz,vv,tt,vol⟩ := det
  have group := an_group w
  obtain ⟨n,en,_⟩ := group.inverse e
  have nn := (an_left w en).mpr (an_swap w en)
  have neg {a b c l m : X} (ab : am_mul Q e o a b c)
      (al : IntrinsicSum Q a l o) (bm : IntrinsicSum Q b m o) : am_mul Q e o l m c :=
    aq_quad w nn ab ((an_left w en).mpr al) ((an_left w en).mpr bm) am_one_left
  obtain ⟨r',iv',_⟩ := am_total w (ad_axis w iv) v'
  obtain ⟨s',jt',_⟩ := am_total w (ad_axis w jt) t'
  have rr := ag_distrib w vv iv iv' (am_zero_right w (ad_axis w iv))
  have ss := ag_distrib w tt jt jt' (am_zero_right w (ad_axis w jt))
  obtain ⟨g,m,k',p,q,l,z',sum,cg,rs',hm,hh,hl,pd,lk⟩ :=
    diagonal_cubic w vol (neg xy xx yy) (neg zt zz tt) (neg vu vv uu)
      (neg xz xx zz) iv' (neg uy uu yy) jt'
  obtain ⟨k,rs⟩ := group.reversible.toProbeSum.total r s
  have kk := raq_medial w rr ss rs rs' (group.reversible.toProbeSum.zero (ra_origin w) o).1
  exact ⟨g,m,k,p,q,l,z',sum,cg,rs,hm,hh,hl,pd,ro_back w lk (an_swap w kk)⟩

#print axioms CenteredDet
#print axioms RankCubic
#print axioms diagonal_cubic
#print axioms centered_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
