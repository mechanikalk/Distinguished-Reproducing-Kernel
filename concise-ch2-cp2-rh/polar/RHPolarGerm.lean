import RHPolarDrift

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Exact fifth-order remainder in the normalized coordinate S.
    Write y=S³ and z=2A. Then (1+C)(y-z) is the signed S⁵.
    This factorization holds on the whole positive chart. -/
theorem polar_remainder (w : rw_marked Q e o f M D P)
    (pc : ro_positive Q e o c) (cc : am_mul Q e o c c m)
    (ib : hs_sign Q o sign i b) (mb : IntrinsicSum Q m b e)
    (yc : am_mul Q e o y c z) :
    ∃ a g k l, IntrinsicSum Q e c a ∧ ro_positive Q e o a ∧
      IntrinsicSum Q z g y ∧ am_mul Q e o a g k ∧ am_mul Q e o y i l ∧ hs_sign Q o sign l k := by
  have rc := ad_axis w cc
  have ry := ad_axis w yc
  obtain ⟨a,_,ec,_⟩ := ah_sum w am_unit rc
  obtain ⟨g,zg⟩ := (an_group w).reversible.onto z y
  obtain ⟨j,ym,_⟩ := am_total w ry m
  obtain ⟨k,yb,_⟩ := am_total w ry b
  obtain ⟨l,yi,_⟩ := am_total w ry i
  obtain ⟨p,cg,_⟩ := am_total w rc g
  obtain ⟨v,pv⟩ := (an_group w).reversible.toProbeSum.total p g
  have jk := ag_distrib w mb ym yb (am_one_right w ry)
  have zc := am_compose w yc cc ym
  have jp := ag_distrib w zg (aq_comm w zc rc) cg (aq_comm w yc rc)
  have vk := (an_group w).cancel (az_rotate w jp pv zg) jk am_refl
  obtain ⟨h,ah,_⟩ := am_total w (an_sum_axis w am_unit rc ec) g
  have hv := (an_group w).single (ad_right w (an_group w) ec am_one_left cg ah) (an_swap w pv)
  exact ⟨a,g,k,l,ec,ro_rise w (ro_unit w).1 pc ec,zg,am_move w ah am_refl am_refl
    (am_trans hv vk),yi,hs_sign_scale w ib yi yb⟩

/-- In the doubled normalized coordinate u=2S the leading coefficient
    is 1/16. Four doublings of A differ from u³ by eight times the
    remainder above. No estimate of a transcendental function is used. -/
theorem polar_doubling (w : rw_marked Q e o f M D P)
    (ss : am_mul Q e o s s i) (sy : am_mul Q e o s i y)
    (zg : IntrinsicSum Q z g y) :
    ∃ u b h j k l m p, IntrinsicSum Q s s u ∧ hs_cube Q e o u p ∧
      IntrinsicSum Q z z b ∧ IntrinsicSum Q b b h ∧ IntrinsicSum Q h h j ∧
      IntrinsicSum Q g g k ∧ IntrinsicSum Q k k l ∧ IntrinsicSum Q l l m ∧
      IntrinsicSum Q j m p := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨u,su⟩ := add s s
  obtain ⟨q,iq⟩ := add i i
  obtain ⟨v,qv⟩ := add q q
  obtain ⟨b,zb⟩ := add z z
  obtain ⟨h,bh⟩ := add b b
  obtain ⟨j,hj⟩ := add h h
  obtain ⟨k,gk⟩ := add g g
  obtain ⟨l,kl⟩ := add k k
  obtain ⟨m,lm⟩ := add l l
  obtain ⟨d,yd⟩ := add y y
  obtain ⟨r,dr⟩ := add d d
  obtain ⟨p,rp⟩ := add r r
  have rs := ad_axis w ss
  have ru := an_sum_axis w rs rs su
  obtain ⟨f',us,_⟩ := am_total w ru s
  have fq := grp.single (ad_right w grp su ss ss us) iq
  have uq := am_move w us am_refl am_refl fq
  obtain ⟨v',uu,_⟩ := am_total w ru u
  have uv := grp.single (ag_distrib w su uq uq uu) qv
  obtain ⟨d',ui,_⟩ := am_total w ru i
  have ud := am_move w ui am_refl am_refl (grp.single (ad_right w grp su sy sy ui) yd)
  obtain ⟨r',uq',_⟩ := am_total w ru q
  have ur := am_move w uq' am_refl am_refl (grp.single (ag_distrib w iq ud ud uq') dr)
  obtain ⟨p',up,_⟩ := am_total w ru v
  have vp := am_move w up am_refl am_refl (grp.single (ag_distrib w qv ur ur up) rp)
  have bk := raq_medial w zg zg zb gk yd
  have hl := raq_medial w bk bk bh kl dr
  exact ⟨u,b,h,j,k,l,m,p,su,⟨v,am_move w uu am_refl am_refl uv,vp⟩,
    zb,bh,hj,gk,kl,lm,raq_medial w hl hl hj lm rp⟩

/-- The homogeneous closing point is present on the compact face.
    At C=0 the extended product S³ C gives zero volume. -/
theorem polar_closing (w : rw_marked Q e o f M D P) :
    hs_pair Q e o true o e o e e ∧
    ∀ s y z a, hs_cube Q e o s y → am_mul Q e o y o z → IntrinsicSum Q a a z → SameRow Q a o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨⟨o,o,e,e,am_star_zero,am_zero_left,ap_scalar w am_unit,am_refl,(zero e).1⟩,?_⟩
  exact fun _ _ _ _ _ yz aa => ri_half_unique w aa (zero o).1 ((am_zero w yz).mpr (.inr am_refl))

#print axioms polar_remainder
#print axioms polar_doubling
#print axioms polar_closing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
