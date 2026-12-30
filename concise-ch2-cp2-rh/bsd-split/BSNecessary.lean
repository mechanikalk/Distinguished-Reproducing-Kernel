import BSNecessaryExpand
import BSProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d k m n q s t u x y T : X}

/-- For b = u² + t² and a = 2ut take B = u² − t². The two
    square tests follow from b² − B² = a² and 2(b + B) = (2u)². -/
theorem bs_second (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o)
    (bb : am_mul Q e o b b d) (qd : IntrinsicSum Q q d T)
    (ru : ZRational Q e o u) (rn : ZRational Q e o n)
    (uu : am_mul Q e o u u m) (tt : am_mul Q e o t t n) (ut : am_mul Q e o u t k)
    (mn : IntrinsicSum Q m n b) (kk : IntrinsicSum Q k k a) : BCSecond Q e o b T := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  have au := ad_axis w uu
  have at' := ad_axis w tt
  obtain ⟨B,nB⟩ := grp.reversible.onto n m
  have rB := zr_sub w (zr_mul w ru ru uu) rn nB
  obtain ⟨l,ul⟩ := add u u
  obtain ⟨j,tj⟩ := add t t
  have al := an_sum_axis w au au ul
  obtain ⟨c,uc,_⟩ := am_total w au l
  obtain ⟨r,tr,_⟩ := am_total w at' j
  have bB := defect_assoc w mn nB (ag_distrib w ul uu uu uc)
  have Br := az_rotate w (an_swap w nB) (ag_distrib w tj tt tt tr) mn
  obtain ⟨_,tl,_⟩ := am_total w at' l
  obtain ⟨_,ju,_⟩ := am_total w (an_sum_axis w at' at' tj) u
  have tu := aq_comm w ut at'
  have first := am_move w tl am_refl am_refl (grp.single (ag_distrib w ul tu tu tl) kk)
  have second := am_move w ju am_refl am_refl (grp.single (ad_right w grp tj tu tu ju) kk)
  have rc := aq_quad w first second tr (aq_comm w uc al) aa
  obtain ⟨_,BB,_⟩ := am_total w (zr_axis w rB) B
  have gap := bp_square_gap w BB bb (an_swap w bB) Br rc
  have read := grp.single (an_swap w (ro_back w gap (an_swap w qs))) qd
  obtain ⟨L,ll,_⟩ := am_total w al l
  exact ⟨B,c,L,rB,am_move w BB am_refl am_refl read,bB,
    ad_right w grp ul uc uc ll,l,zr_add w ru ru ul,ll⟩

/-- The rational and a-coefficients of a square above b + a are
    forced separately. The comparison uses no choice of a square root. -/
theorem bs_necessary (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (na : ¬ ZRational Q e o a)
    (rq : ZRational Q e o q) (qs : IntrinsicSum Q q s o)
    (rb : ZRational Q e o b) (bb : am_mul Q e o b b d) (qd : IntrinsicSum Q q d T)
    (ba : IntrinsicSum Q b a x) (hy : BSRow Q e o a y) (yy : am_mul Q e o y y x) :
    BCSecond Q e o b T := by
  obtain ⟨u,v,t,ru,rv,va,uy⟩ := hy
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨m,uu,_⟩ := am_total w (zr_axis w ru) u
  obtain ⟨V,vv,_⟩ := am_total w (zr_axis w rv) v
  obtain ⟨n,Vs,_⟩ := am_total w (zr_axis w (zr_mul w rv rv vv)) s
  have tt := rr_square_product w vv aa va Vs
  have rn := zr_mul w (zr_mul w rv rv vv) (zr_neg w rq qs) Vs
  obtain ⟨p,mn⟩ := add m n
  have rp := zr_add w (zr_mul w ru ru uu) rn mn
  obtain ⟨k,ut,_⟩ := am_total w (zr_axis w ru) t
  obtain ⟨r,uv,_⟩ := am_total w (zr_axis w ru) v
  have ra := am_compose w uv va ut
  obtain ⟨z,rr⟩ := add r r
  have rz := zr_add w (zr_mul w ru rv uv) (zr_mul w ru rv uv) rr
  obtain ⟨_,za,_⟩ := am_total w (zr_axis w rz) a
  have kk := ad_right w grp rr ra ra za
  have read := (bs_expand w uu tt ut uy mn kk).mp yy
  have one := zr_whole w (.inl (count_one w))
  obtain ⟨pb,ze⟩ := bs_unique w na rp rz rb one za am_one_left read ba
  exact bs_second w aa qs bb qd ru rn uu tt ut
    ((ag_rows w am_refl am_refl pb).mp mn)
    ((ag_rows w am_refl am_refl (am_congr w za am_one_left ze am_refl)).mp kk)

#print axioms bs_second
#print axioms bs_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
