import RHGramRatios
import RHRadialGram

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

/-- Work in one compact chart. With x = (2,1) and y,z = (±1,−1), the two
    last diagonals agree and the two mixed comparisons are 2 and −2.
    The unit term cancels the contribution from the last coordinate. -/
theorem phase_points (w : rw_marked Q e o f M D P) :
    ∃ x y z p q b c, IntrinsicSum Q e e b ∧ IntrinsicSum Q b c o ∧
      hs_pair Q e o true e x e x p ∧ hs_pair Q e o true e y e y q ∧
      hs_pair Q e o true e z e z q ∧ hs_pair Q e o true e x e y b ∧
      hs_pair Q e o true e x e z c := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨b,ee⟩ := add e e
  obtain ⟨q,eb⟩ := add e b
  obtain ⟨n,en,_⟩ := group.inverse e
  obtain ⟨c,bc,_⟩ := group.inverse b
  have rb := an_sum_axis w am_unit am_unit ee
  have sn := an_self w en
  have nn := (an_left w en).mpr (an_swap w en)
  obtain ⟨x,ax⟩ := hp_coords_total w (A:=(e,b,e)) ⟨am_unit,rb,am_unit⟩
  obtain ⟨p,xx⟩ := hs_total w true am_unit am_unit x x
  have build {a j : X} (sa : am_star Q e o a a) (aa : am_mul Q e o a a e)
      (ba : am_mul Q e o b a j) :
      ∃ y, hs_pair Q e o true e y e y q ∧ hs_pair Q e o true e x e y j := by
    obtain ⟨y,ay⟩ := hp_coords_total w (A:=(e,a,n)) ⟨am_unit,ad_axis w aa,ad_axis w nn⟩
    have correct : hp_correct Q e o true (e,a,n) (e,a,n) :=
      ⟨a,n,am_star_one,sa,sn,am_refl,am_refl⟩
    obtain ⟨t,jn⟩ := add j n
    exact ⟨y,hp_evaluate w ay ay correct ⟨e,e,e,b,am_one_left,aa,nn,ee,eb⟩,
      hp_evaluate w ax ay correct ⟨e,j,n,t,am_one_left,ba,am_one_left,jn,
        an_swap w (ro_back w jn (an_swap w en))⟩⟩
  obtain ⟨y,yy,xy⟩ := build am_star_one am_one_left (am_one_right w rb)
  obtain ⟨z,zz,xz⟩ := build sn nn ((an_right w en rb).mpr bc)
  exact ⟨x,y,z,p,q,b,c,ee,bc,xx,yy,zz,xy,xz⟩

/-- All three pair moduli agree exactly. The normalized cycle values
    are real, opposite and nonzero. No phase or point is supplied. -/
theorem phase_witness (w : rw_marked Q e o f M D P) :
    ∃ x y z a b c r s,
      GramCross Q e o true (e,o) (e,x) (e,x) (e,o) a ∧
      GramCross Q e o true (e,x) (e,y) (e,y) (e,x) b ∧
      GramCross Q e o true (e,x) (e,z) (e,z) (e,x) b ∧
      GramCross Q e o true (e,y) (e,o) (e,o) (e,y) c ∧
      GramCross Q e o true (e,z) (e,o) (e,o) (e,z) c ∧
      CycleTriangle Q e o true (e,o) (e,x) (e,y) r ∧
      CycleTriangle Q e o true (e,o) (e,x) (e,z) s ∧
      am_star Q e o r r ∧ am_star Q e o s s ∧ IntrinsicSum Q r s o ∧ ¬ SameRow Q r s := by
  obtain ⟨x,y,z,p,q,b,c,ee,bc,xx,yy,zz,xy,xz⟩ := phase_points w
  have ne := am_one_live w
  have pb := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have bb := ro_self w pb.1
  have cc := ro_difference w bb am_star_zero bc
  have pp := compact_positive w xx
  have qq := compact_positive w yy
  have group := an_group w
  obtain ⟨n,en,_⟩ := group.inverse e
  have nn := (an_left w en).mpr (an_swap w en)
  have nb := (an_left w en).mpr bc
  have nc := aq_live w nb (fun h => ne ((am_zero w nn).mpr (.inl h))) pb.2
  obtain ⟨a,ap⟩ := ap_divide w (hs_axis w xx) am_unit pp.2
  obtain ⟨l,lq⟩ := ap_divide w (hs_axis w yy) am_unit qq.2
  obtain ⟨t,i,j,bi,pq,nj,tj⟩ := (fraction_domain w (hs_axis w xy) (hs_axis w xy)
    (hs_axis w xx) (hs_axis w yy)).mpr ⟨pp.2,qq.2⟩
  have ci := aq_quad w nn bi nb nb am_one_left
  obtain ⟨u,up⟩ := ap_divide w (hs_axis w xx) (hs_axis w xy) pp.2
  obtain ⟨v,uv,_⟩ := group.inverse u
  have vp := am_compose w ((an_left w en).mpr uv) up nb
  obtain ⟨r,ul,_⟩ := am_total w (ad_axis w up) l
  obtain ⟨s,vl,_⟩ := am_total w (ad_axis w vp) l
  have rs := ad_right w group uv ul vl am_zero_left
  have pr := ro_product w (ro_quot w pp.1 pb.1 pp.2 up) (ro_quot w qq.1 (ro_unit w).1 qq.2 lq) ul
  have nr := aq_live w ul (fun h => pb.2 ((am_zero w up).mpr (.inl h)))
    (fun h => ne ((am_zero w lq).mpr (.inl h)))
  have oo := (radial_origin w true o).1
  obtain ⟨xo,ox⟩ := radial_origin w true x
  obtain ⟨yo,oy⟩ := radial_origin w true y
  obtain ⟨zo,oz⟩ := radial_origin w true z
  have first : CycleEdge Q e o true (e,o) (e,x) e := ⟨e,e,oo,ox,ne,ne,am_one_left⟩
  exact ⟨x,y,z,a,t,l,r,s,
    ⟨e,e,e,p,ox,xo,oo,xx,e,p,am_one_left,am_one_left,pp.2,ap⟩,
    ⟨b,b,p,q,xy,hs_swap w xy bb,xx,yy,i,j,bi,pq,nj,tj⟩,
    ⟨c,c,p,q,xz,hs_swap w xz cc,xx,zz,i,j,ci,pq,nj,tj⟩,
    ⟨e,e,q,e,yo,oy,yy,oo,e,q,am_one_left,am_one_right w (hs_axis w yy),qq.2,lq⟩,
    ⟨e,e,q,e,zo,oz,zz,oo,e,q,am_one_left,am_one_right w (hs_axis w zz),qq.2,lq⟩,
    ⟨e,u,l,u,first,⟨p,b,xx,xy,pp.2,pb.2,up⟩,⟨q,e,yy,yo,qq.2,ne,lq⟩,am_one_left,ul⟩,
    ⟨e,v,l,v,first,⟨p,c,xx,xz,pp.2,nc,vp⟩,⟨q,e,zz,zo,qq.2,ne,lq⟩,am_one_left,vl⟩,
    ro_self w pr,ro_difference w (ro_self w pr) am_star_zero rs,rs,
    fun eq => nr ((an_fixed w rs).mp eq)⟩

#print axioms phase_points
#print axioms phase_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
