import RHZonalDensity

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

variable {sign : Bool} {h : X}

/-- On the radial vector x the rank-one update multiplies by D.
    The full inverse metric therefore sends x to D² x. -/
theorem zonal_back_axis (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x s) (sa : hs_sign Q o sign s a)
    (base : IntrinsicSum Q e a d) (dd : am_mul Q e o d d c) :
    ∃ y, ChartBack Q e o sign x x x y ∧ am_mul Q e o c x y := by
  have rd := ad_axis w dd
  obtain ⟨i,ai,_⟩ := am_total w (hs_sign_axis w xx.1 sa) x
  obtain ⟨p,dx,_⟩ := am_total w rd x
  obtain ⟨y,dp,_⟩ := am_total w rd p
  have tilt : Tilt Q e o sign x x x p :=
    ⟨a,i,⟨s,xx,sa⟩,ai,ad_right w (an_group w) base am_one_left ai dx⟩
  exact ⟨y,⟨d,p,(hs_affine w).mpr ⟨s,a,xx,sa,base⟩,tilt,dp⟩,am_compose w dd dx dp⟩

/-- The coordinate Jacobian h enters twice. D² h² = t², whence
    (s D²)h² = ε q t and multiplication by q gives ε q² t. -/
theorem zonal_symbol_product (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (sa : hs_sign Q o sign s a)
    (dt : am_mul Q e o d t e) (dq : am_mul Q e o d q a)
    (tt : am_mul Q e o t t b) (bh : hs_sign Q o sign b h)
    (dd : am_mul Q e o d d c) (hh : am_mul Q e o h h j) :
    ∃ u S r k p l, am_mul Q e o s c u ∧ am_mul Q e o u j S ∧
      am_mul Q e o q t r ∧ hs_sign Q o sign r S ∧
      am_mul Q e o q q k ∧ am_mul Q e o k t p ∧ hs_sign Q o sign p l ∧
      am_mul Q e o q S l := by
  have rt := ad_axis w tt
  have rb := am_closed w tt rt
  obtain ⟨i,dh,ti⟩ := zonal_jacobian w dt tt bh
  have cj := aq_quad w dh dh dd hh (signed_product_cancel w rt rt tt ti ti)
  obtain ⟨u,sc,_⟩ := am_total w rs c
  obtain ⟨S,sb,_⟩ := am_total w rs b
  obtain ⟨v,tv,_⟩ := am_total w rt a
  have ta := am_move w tv am_refl am_refl (am_rev (am_assoc w (am_reverse w dt) dq am_one_left tv))
  have rq := am_closed w ta (hs_sign_axis w rs sa)
  obtain ⟨r,tq,_⟩ := am_total w rt q
  have qt := aq_comm w tq rq
  have rS := hs_sign_scale w (hs_reverse_sign w sa) (am_compose w tt ta tq) (aq_comm w sb rb)
  obtain ⟨k,qq,_⟩ := am_total w rq q
  obtain ⟨p,qr,_⟩ := am_total w rq r
  obtain ⟨l,qS,_⟩ := am_total w rq S
  exact ⟨u,S,r,k,p,l,sc,am_compose w sc cj sb,qt,rS,qq,am_compose w qq qt qr,
    hs_sign_scale w rS qr qS,qS⟩

/-- Recover both the symbol and its density-weighted value on the
    actual radial chart. The contraction u is read against x after
    applying the inverse metric, and q is the measured radial density.
    No division by the radial coordinate is needed. -/
theorem zonal_symbol (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign e x e o q t) :
    ∃ s a d b h m v z c y j u S r k p l,
      ap_value Q e o x x s ∧ hs_sign Q o sign s a ∧ IntrinsicSum Q e a d ∧
      ¬ SameRow Q d o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o d t e ∧ am_mul Q e o d q a ∧
      am_mul Q e o t t b ∧ hs_sign Q o sign b h ∧ ¬ SameRow Q h o ∧
      (∃ i, am_mul Q e o d h i ∧ hs_sign Q o sign t i) ∧
      hs_cube Q e o t m ∧ PlaneDet Q e o f (ChartMetric Q e o sign x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o sign x x) m ∧
      am_mul Q e o q b v ∧ hs_sign Q o sign v z ∧ am_mul Q e o s m z ∧ am_mul Q e o q h z ∧
      am_mul Q e o d d c ∧ ChartBack Q e o sign x x x y ∧ ChartMetric Q e o sign x x y x ∧
      am_mul Q e o c x y ∧ am_mul Q e o h h j ∧ ap_value Q e o y x u ∧
      am_mul Q e o s c u ∧ am_mul Q e o u j S ∧ am_mul Q e o q t r ∧ hs_sign Q o sign r S ∧
      am_mul Q e o q q k ∧ am_mul Q e o k t p ∧ hs_sign Q o sign p l ∧ am_mul Q e o q S l := by
  obtain ⟨s,a,d,b,h,m,v,z,xx,sa,base,nd,qt,dt,dq,tt,bh,nh,jac,tm,det,resp,qb,vz,sm,qh⟩ :=
    zonal_density w read
  have rd := ad_axis w dt
  have rh := hs_sign_axis w (am_closed w tt (ad_axis w tt)) bh
  obtain ⟨c,dd,_⟩ := am_total w rd d
  obtain ⟨j,hh,_⟩ := am_total w rh h
  obtain ⟨y,back,cy⟩ := zonal_back_axis w xx sa base dd
  have diag : hs_pair Q e o sign e x e x d := (hs_affine w).mpr ⟨s,a,xx,sa,base⟩
  have metric : ChartMetric Q e o sign x x y x := ⟨fun zero => nd ((hs_zero w diag).mpr zero),back⟩
  obtain ⟨u,S,r,k,p,l,sc,rest⟩ := zonal_symbol_product w xx.1 sa dt dq tt bh dd hh
  have yx := ap_linear w xx cy (aq_comm w sc (am_closed w dd rd))
  exact ⟨s,a,d,b,h,m,v,z,c,y,j,u,S,r,k,p,l,xx,sa,base,nd,qt,dt,dq,tt,bh,nh,jac,tm,det,resp,
    qb,vz,sm,qh,dd,back,metric,cy,hh,yx,sc,rest⟩

#print axioms zonal_back_axis
#print axioms zonal_symbol_product
#print axioms zonal_symbol
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
